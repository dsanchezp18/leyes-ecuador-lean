# ============================================================
# Extraer el texto de las ediciones del Registro Oficial
# Author: Daniel Sanchez
# Purpose: Pasar cada PDF bajado del Registro Oficial a texto plano. Las
#          páginas vienen a dos columnas: se leen los bloques de la columna
#          izquierda de arriba abajo y luego los de la derecha. Los bloques
#          que ocupan todo el ancho (cabeceras, títulos) van antes o después
#          de las columnas según su altura en la página. Algunas ediciones
#          (la enmienda de 2021, la del Art. 138 en 2024) traen páginas que
#          son imágenes sin capa de texto: esas se leen con OCR (Tesseract,
#          en español), y su encabezado dice "(OCR)".
# Inputs:  data/raw/registro-oficial/*.pdf; tesseract con el idioma "spa"
# Outputs: data/texto/<id>.txt, con una línea "=== página N ===" por página
# ============================================================

# %% 0. Setup
import logging
import re
import subprocess
import unicodedata
from pathlib import Path

import fitz

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("extraer_texto")

project_root = Path(__file__).resolve().parent.parent
pdf_dir = project_root / "data" / "raw" / "registro-oficial"
text_dir = project_root / "data" / "texto"

# Margen, en puntos, para decidir si un bloque cabe en una columna.
column_margin = 15

# Una página con menos caracteres que esto y con alguna imagen se lee con
# OCR. Las páginas de texto del Registro Oficial tienen miles; las de firma
# o las escaneadas, solo la cabecera.
min_text_chars = 400
ocr_dpi = 300

# %% 1. Read inputs
text_dir.mkdir(parents=True, exist_ok=True)
pdf_paths = sorted(pdf_dir.glob("*.pdf"))

# %% 2. Extract text, column by column
for pdf_path in pdf_paths:
    pages = []
    with fitz.open(pdf_path) as document:
        for page_number, page in enumerate(document, start=1):
            middle = page.rect.width / 2
            blocks = [b for b in page.get_text("blocks", sort=True) if b[6] == 0]
            left = [b for b in blocks if b[2] <= middle + column_margin]
            right = [b for b in blocks if b[0] >= middle - column_margin]
            wide = [b for b in blocks if b not in left and b not in right]

            # Los bloques anchos que están sobre las columnas van primero;
            # los que están debajo, al final.
            column_top = min((b[1] for b in left + right), default=page.rect.height)
            top = [b for b in wide if b[1] < column_top]
            bottom = [b for b in wide if b[1] >= column_top]

            ordered = (
                top
                + sorted(left, key=lambda b: b[1])
                + sorted(right, key=lambda b: b[1])
            )
            ordered += bottom
            body = "\n".join(b[4].strip() for b in ordered)

            # Página escaneada: se pasa la imagen a Tesseract. El modo 1
            # separa las columnas por su cuenta.
            label = ""
            if len(body) < min_text_chars and page.get_images():
                image = page.get_pixmap(dpi=ocr_dpi).tobytes("png")
                body = subprocess.run(
                    ["tesseract", "-", "-", "-l", "spa", "--psm", "1"],
                    input=image,
                    capture_output=True,
                    check=True,
                ).stdout.decode("utf-8")
                label = " (OCR)"

            # Las ligaduras "ﬁ" y "ﬂ" vienen seguidas de un espacio que parte
            # la palabra ("codiﬁ cación"); se quita y se pasan a letras.
            body = re.sub(r"([ﬁﬂ]) (?=[a-záéíóúñ])", r"\1", body)
            body = unicodedata.normalize("NFKC", body)
            pages.append(f"=== página {page_number}{label} ===\n{body}")

    # %% 4. Write outputs
    (text_dir / f"{pdf_path.stem}.txt").write_text(
        "\n".join(pages) + "\n", encoding="utf-8"
    )

logger.info("%d textos en %s", len(pdf_paths), text_dir)
