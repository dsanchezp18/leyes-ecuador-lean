# ============================================================
# Remisiones de la Constitución
# Author: Daniel Sanchez
# Purpose: Buscar en la Constitución las remisiones a artículos por número
#          ("artículo 27") y las leyes que nombra ("Código del Trabajo"), en
#          el texto de 2008 (R.O. 449) y en los artículos reformados del
#          texto vigente (copia de Lexis), y decir si la ley citada sigue
#          vigente. El texto de 2008 se parte en cuerpo (Arts. 1 a 444),
#          disposiciones transitorias, disposición derogatoria y Régimen de
#          Transición, que numera sus artículos desde 1.
# Inputs:  data/texto/constitucion-2008.txt
#          data/raw/comparacion/constitucion-lexis-2024.pdf (pdftotext)
# Outputs: data/remisiones/constitucion.csv
# ============================================================

# %% 0. Setup
import csv
import logging
import re
import subprocess
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("remisiones_constitucion")

project_root = Path(__file__).resolve().parent.parent
base_path = project_root / "data" / "texto" / "constitucion-2008.txt"
current_path = (
    project_root / "data" / "raw" / "comparacion" / "constitucion-lexis-2024.pdf"
)
output_path = project_root / "data" / "remisiones" / "constitucion.csv"

reference_pattern = re.compile(r"\bart[íi]culos?\s+\d+[^.;]{0,80}", flags=re.IGNORECASE)
law_pattern = re.compile(
    r"\b(?:Ley|C[óo]digo) (?:Org[áa]nica )?(?:de|del|para) [A-ZÁÉÍÓÚ][^.;,]{3,70}"
)

# Estado de cada ley que nombra la Constitución, con la norma que la derogó.
# Las derogatorias se leyeron en las ediciones oficiales que baja
# scripts/descargar_registro_oficial.py (cootad.pdf y
# codigo-democracia-derogatoria-2009-04-27-s578.pdf).
law_status = {
    "código de trabajo": "vigente (el nombre oficial es Código del Trabajo)",
    "código del trabajo": "vigente",
    "ley orgánica de régimen municipal": (
        "derogada por el COOTAD, R.O.-S. 303, 19-X-2010"
    ),
    "ley orgánica de elecciones": (
        "derogada por el Código de la Democracia, R.O.-S. 578, 27-IV-2009"
    ),
    "ley orgánica del control del gasto electoral": (
        "derogada por el Código de la Democracia, R.O.-S. 578, 27-IV-2009"
    ),
}


def clean(text: str) -> str:
    """Una sola línea, sin cortes de palabra."""
    return re.sub(r"\s+", " ", re.sub(r"-\s*\n\s*", "", text))


def split_articles(text: str) -> dict[int, str]:
    """Texto de cada artículo por su número. Un encabezado cuenta solo si su
    número sigue al anterior (saltos de hasta cinco, o repetido): las notas
    de Lexis copian encabezados de otros artículos y normas."""
    parts = re.split(r"\bArt\. (\d+)\.\s?-", text)
    articles: dict[int, str] = {}
    current = 0
    for heading, body in zip(parts[1::2], parts[2::2], strict=True):
        number = int(heading)
        if current <= number <= current + 5:
            current = number
        else:
            body = f"Art. {heading}.- {body}"
        articles[current] = articles.get(current, "") + " " + body
    return articles


def status_of(law: str) -> str:
    name = law.lower()
    return next((s for key, s in law_status.items() if name.startswith(key)), "")


# %% 1. Read inputs
base = clean(base_path.read_text(encoding="utf-8"))
current = subprocess.run(
    ["pdftotext", "-enc", "UTF-8", str(current_path), "-"],
    capture_output=True,
    check=True,
).stdout.decode("utf-8")
current = clean(
    re.sub(
        r"CONSTITUCI[ÓO]N DE LA REP[ÚU]BLICA DEL ECUADOR\s+P[áa]gina \d+ de \d+",
        " ",
        current,
    )
)

# %% 2. Split the 2008 text into its parts
# El índice del R.O. repite los títulos de las partes; se busca cada uno
# después del Art. 444.
end_body = base.find("DISPOSICIONES TRANSITORIAS", base.find("Art. 444.-"))
start_repeal = base.find("DISPOSICIÓN DEROGATORIA", end_body)
start_regime = base.find("RÉGIMEN DE TRANSICIÓN", start_repeal)
sections = {
    "Arts. 1 a 444": split_articles(base[base.find("Art. 1.-", 5000) : end_body]),
    "Disposiciones transitorias": {0: base[end_body:start_repeal]},
    "Disposición derogatoria": {0: base[start_repeal:start_regime]},
    "Régimen de Transición": split_articles(base[start_regime:]),
}

# Artículos que Lexis anota como reformados, con su texto vigente sin las
# notas ni las concordancias.
current_articles = split_articles(current)
reformed = {
    number: re.split(r"Nota:|CONCORDANCIAS:|JURISPRUDENCIA:", text)[0]
    for number, text in current_articles.items()
    if re.search(
        r"Nota: (?:Art[íi]culo|Numeral|Inciso|Literal)[^.]{0,40}"
        r"(?:reformad|sustituid|agregad|derogad|enmendad)",
        text,
    )
}

# %% 3. Find references and named laws
rows = []
for section, articles in sections.items():
    for number, text in articles.items():
        for kind, pattern in [("artículo", reference_pattern), ("ley", law_pattern)]:
            for match in pattern.finditer(text):
                rows.append(
                    {
                        "texto": "2008",
                        "parte": section,
                        "articulo": number or "",
                        "tipo": kind,
                        "referencia": match.group(0)[:120],
                        "estado_ley": status_of(match.group(0))
                        if kind == "ley"
                        else "",
                    }
                )

# En los artículos reformados, solo las remisiones que no estaban en 2008.
for number, text in reformed.items():
    original = sections["Arts. 1 a 444"].get(number, "")
    for kind, pattern in [("artículo", reference_pattern), ("ley", law_pattern)]:
        for match in pattern.finditer(text):
            if match.group(0) not in original:
                rows.append(
                    {
                        "texto": "vigente",
                        "parte": "Arts. 1 a 444",
                        "articulo": number,
                        "tipo": kind,
                        "referencia": match.group(0)[:120],
                        "estado_ley": status_of(match.group(0))
                        if kind == "ley"
                        else "",
                    }
                )

# %% 4. Write outputs
output_path.parent.mkdir(parents=True, exist_ok=True)
fields = ["texto", "parte", "articulo", "tipo", "referencia", "estado_ley"]
with output_path.open("w", newline="", encoding="utf-8") as handle:
    writer = csv.DictWriter(handle, fieldnames=fields)
    writer.writeheader()
    writer.writerows(rows)

logger.info(
    "%d artículos reformados en el texto vigente; %d remisiones por número en "
    "los Arts. 1 a 444; %d filas en total",
    len(reformed),
    sum(r["tipo"] == "artículo" and r["parte"] == "Arts. 1 a 444" for r in rows),
    len(rows),
)
