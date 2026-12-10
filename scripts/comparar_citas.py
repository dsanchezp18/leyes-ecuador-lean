# ============================================================
# Comparar las citas de los archivos Lean con el texto vigente
# Author: Daniel Sanchez
# Purpose: Buscar cada texto citado en los comentarios de los archivos Lean
#          (bloques "> ..." y frases entre comillas) en dos textos de cada
#          norma: el texto vigente consolidado (copias de Lexis: Código del
#          Trabajo con reformas hasta el 2026-04-09, Constitución hasta el
#          2024-05-30) y el texto original del Registro Oficial. Una cita que
#          solo está en el original quedó desactualizada por una reforma.
#          Las citas con "[...]" se parten en fragmentos y se busca cada uno.
#          También comprueba que la cita esté en el artículo que nombra el
#          comentario donde aparece ("Art. 7, numeral 2:" o "Arts. 442 y
#          444"); si el comentario no nombra ninguno, cuentan los que nombra
#          el encabezado del archivo.
#          La comparación es por palabras: se ignoran mayúsculas, puntuación,
#          saltos de línea, guiones de corte de palabra, pies de página y las
#          notas de reforma entre paréntesis.
# Inputs:  LeyesEcuador/{Constitucion,CodigoTrabajo}/*.lean
#          data/raw/comparacion/*.pdf (pdftotext), data/texto/*.txt
# Outputs: data/verificacion-citas.csv
# ============================================================

# %% 0. Setup
import csv
import logging
import re
import subprocess
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("comparar_citas")

project_root = Path(__file__).resolve().parent.parent
text_dir = project_root / "data" / "texto"
current_dir = project_root / "data" / "raw" / "comparacion"
output_path = project_root / "data" / "verificacion-citas.csv"

lean_dirs = {"Constitucion": "constitucion-2008", "CodigoTrabajo": "codigo-trabajo"}
current_files = {
    "constitucion-2008": "constitucion-lexis-2024.pdf",
    "codigo-trabajo": "codigo-trabajo-lexis-2026.pdf",
}

# Citas de menos de cinco palabras ("durante el día") no identifican un
# artículo y se dejan fuera.
min_words = 5


def to_words(text: str) -> str:
    """Texto en minúsculas, sin puntuación ni cortes de palabra."""
    text = re.sub(r"-\s*\n\s*", "", text.lower())
    return " ".join(re.findall(r"[0-9a-záéíóúñü]+", text))


def split_articles(text: str, strict: bool = False) -> dict[int, str]:
    """Texto de cada artículo, en palabras, por su número. Un encabezado
    "Art. N.-" cuenta solo si N sigue al anterior (con saltos de hasta cinco,
    o repetido): las notas de Lexis copian artículos de otras normas, y el
    Régimen de Transición de la Constitución vuelve a numerar desde 1. Lo
    demás queda dentro del artículo en curso. Con `strict`, N tiene que ser
    el anterior o el siguiente: la Constitución no tiene huecos, y las notas
    de jurisprudencia que citan "Art. 148" o "Art. 315" no mueven el conteo."""
    parts = re.split(r"\bArt\. (\d+)\.\s?-", text)
    articles: dict[int, str] = {}
    current = 0
    for heading, body in zip(parts[1::2], parts[2::2], strict=True):
        number = int(heading)
        if strict:
            accepted = number == current + 1
        else:
            accepted = current <= number <= current + 5
        if accepted:
            current = number
        else:
            body = f"Art. {heading}.- {body}"
        articles[current] = articles.get(current, "") + " " + to_words(body)
    return articles


def cited_articles(text: str) -> set[int]:
    """Números de artículo que nombra un comentario ("Art. 7.2" cuenta 7)."""
    numbers = set()
    listings = re.findall(r"Arts?\.\s*((?:\d+(?:\.\d+)?(?:,\s*|\s+y\s+)?)+)", text)
    for listing in listings:
        numbers |= {int(n) for n in re.findall(r"(\d+)(?:\.\d+)?", listing)}
    return numbers


# %% 1. Read inputs
# Del texto consolidado se quitan los pies de página y las notas de reforma
# que Lexis intercala entre paréntesis ("(Reformado por ... R.O. 181-S)"),
# que si no cortarían una cita en dos.
sources = {}
for norm, file_name in current_files.items():
    current = subprocess.run(
        ["pdftotext", "-enc", "UTF-8", str(current_dir / file_name), "-"],
        capture_output=True,
        check=True,
    ).stdout.decode("utf-8")
    current = re.sub(
        r"(?:C[ÓO]DIGO DEL TRABAJO|CONSTITUCI[ÓO]N DE LA REP[ÚU]BLICA DEL ECUADOR)"
        r"\s+P[áa]gina \d+ de \d+",
        " ",
        current,
    )
    current = re.sub(
        r"https://edicioneslegales\S*|Todos los derechos[^\n]*|P[áa]g\. \d+ de \d+",
        " ",
        current,
    )
    current = re.sub(
        r"\((?:Reformad|Sustituid|Agregad|Derogad)[^)]*\)\.?-?", " ", current
    )

    # Cuando una sentencia cambia un artículo, Lexis copia el texto anterior
    # en una nota (Art. 459 del Código del Trabajo). Ese texto ya no rige.
    current = re.sub(
        r"Nota: El texto anterior.*?era el siguiente:.*?(?=Nota:|CONCORDANCIAS:)",
        " ",
        current,
        flags=re.DOTALL,
    )
    base = (text_dir / f"{norm}.txt").read_text(encoding="utf-8")
    sources[norm] = {
        "vigente": to_words(current),
        "original": to_words(base),
        "articulos": split_articles(current, strict=norm == "constitucion-2008"),
    }

# %% 2. Collect the quotes in the Lean comments
quotes = []
for folder, norm in lean_dirs.items():
    for lean_path in sorted((project_root / "LeyesEcuador" / folder).glob("*.lean")):
        source = lean_path.read_text(encoding="utf-8")
        header = re.search(r"/-!.*?-/", source, flags=re.DOTALL)
        header_articles = cited_articles(header.group(0)) if header else set()
        for comment in re.finditer(r"/-.*?-/", source, flags=re.DOTALL):
            start_line = source[: comment.start()].count("\n") + 1
            body = comment.group(0)
            claimed = cited_articles(body) or header_articles

            # Bloques de líneas que empiezan con "> ", y frases entre comillas.
            blocks = re.finditer(r"(?:^> .*\n?)+", body, flags=re.MULTILINE)
            inline = re.finditer(r'"([^"]+)"', body)
            for match in list(blocks) + list(inline):
                text = re.sub(r"^> ", "", match.group(0), flags=re.MULTILINE).strip('"')
                line = start_line + body[: match.start()].count("\n")
                for fragment in re.split(r"\[\.\.\.\]|\[…\]", text):
                    words = to_words(fragment)
                    if len(words.split()) >= min_words:
                        quotes.append((lean_path.name, line, norm, words, claimed))

# %% 3. Find each quote in the current and original texts
rows = []
for file_name, line, folder_norm, words, claimed in quotes:
    # Un archivo del Código del Trabajo también cita la Constitución (Art.
    # 328 en Remuneraciones.lean): la cita se atribuye a la norma donde
    # aparece, empezando por la de su carpeta.
    norm = next(
        (
            n
            for n in [folder_norm, *sources]
            if words in sources[n]["vigente"] or words in sources[n]["original"]
        ),
        folder_norm,
    )

    # Si no aparece entera, cuánto de ella aparece en el texto vigente: la
    # parte de sus tramos de cinco palabras que sí están.
    tokens = words.split()
    spans = [" ".join(tokens[i : i + 5]) for i in range(len(tokens) - 4)]
    current = sources[norm]["vigente"]

    # Artículos del texto vigente que contienen la cita. Una cita que empieza
    # con el encabezado ("Art. 62.- Las personas...") se busca sin él.
    body_words = re.sub(r"^art \d+ ", "", words)
    found = sorted(
        number
        for number, text in sources[norm]["articulos"].items()
        if body_words in text
    )
    rows.append(
        {
            "archivo": file_name,
            "linea": line,
            "norma": norm,
            "palabras": len(tokens),
            "en_vigente": "sí" if words in current else "no",
            "en_original": "sí" if words in sources[norm]["original"] else "no",
            "coincidencia_vigente": round(
                sum(span in current for span in spans) / len(spans), 2
            ),
            "articulos_citados": " ".join(map(str, sorted(claimed))),
            "articulo_encontrado": " ".join(map(str, found)),
            "en_articulo_citado": "sí" if set(found) & claimed else "no",
            "cita": words[:120],
        }
    )

# %% 4. Write outputs
with output_path.open("w", newline="", encoding="utf-8") as handle:
    writer = csv.DictWriter(handle, fieldnames=list(rows[0]))
    writer.writeheader()
    writer.writerows(rows)

logger.info(
    "%d citas, %d en el texto vigente, %d solo en el original, "
    "%d fuera del artículo que nombra el comentario",
    len(rows),
    sum(r["en_vigente"] == "sí" for r in rows),
    sum(r["en_vigente"] == "no" and r["en_original"] == "sí" for r in rows),
    sum(r["en_articulo_citado"] == "no" for r in rows),
)
