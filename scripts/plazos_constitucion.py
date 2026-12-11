# ============================================================
# Plazos y umbrales de la Constitución
# Author: Daniel Sanchez
# Purpose: Listar cada plazo ("en el plazo de treinta días") y cada umbral de
#          votación o de firmas ("dos terceras partes", "doce por ciento") del
#          texto vigente, con su artículo. Para cada plazo marca si el mismo
#          artículo dice qué pasa al vencer ("caso contrario", "se entenderá",
#          "transcurrido"). Un plazo sin consecuencia escrita depende de otra
#          norma, o de nadie. Para los umbrales agrupa los que exige la
#          Asamblea Nacional, para ver qué decisión pide qué mayoría.
#          Es una búsqueda por patrones: sirve para encontrar casos, no para
#          contarlos con exactitud.
# Inputs:  scripts/comparar_citas.py (secciones 0 a 2: texto por artículo)
# Outputs: data/plazos-constitucion.csv, data/umbrales-constitucion.csv
# ============================================================

# %% 0. Setup
import csv
import logging
import re
from collections import Counter
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("plazos_constitucion")

project_root = Path(__file__).resolve().parent.parent
checker_path = project_root / "scripts" / "comparar_citas.py"
deadline_path = project_root / "data" / "plazos-constitucion.csv"
threshold_path = project_root / "data" / "umbrales-constitucion.csv"

# Se cuentan horas, días y meses. Los años casi siempre son edades o
# períodos de funciones ("treinta y cinco años", "cuatro años"), no plazos.

# Las disposiciones transitorias vuelven a numerar desde 1; se cuentan solo
# los 444 artículos.
last_article = 444

number_words = (
    "un|uno|una|dos|tres|cuatro|cinco|seis|siete|ocho|nueve|diez|once|doce|quince|veinte"
    "|veinticuatro|treinta|cuarenta|cincuenta|sesenta|setenta|ochenta|noventa|cien|ciento"
    r"|doscientos|trescientos|y|\d+"
)
deadline_pattern = re.compile(rf"\b((?:(?:{number_words}) )+)(horas|días|meses)\b")
consequence_pattern = re.compile(
    r"caso contrario|de no hacerlo|de no haber|si no lo hiciere|si no se|vencido|transcurrido"
    r"|en dicho plazo|en el plazo señalado"
    r"|se entenderá|se considerará|se tendrá|quedará|entrará en vigencia|por el ministerio de la ley"
)
threshold_pattern = re.compile(
    r"(dos terceras partes|tres cuartas partes|tercera parte|cuarta parte|mitad más uno"
    r"|mayoría absoluta|mayoría de|[a-záéíóúñ ]{3,30} por ciento)"
)

# %% 1. Read inputs
checker = checker_path.read_text(encoding="utf-8")
namespace: dict = {"__file__": str(checker_path)}
exec(compile(checker[: checker.index("# %% 2.")], str(checker_path), "exec"), namespace)  # noqa: S102
articles = {
    n: text
    for n, text in namespace["sources"]["constitucion-2008"]["articulos"].items()
    if n <= last_article
}

# Lexis agrega notas, concordancias y jurisprudencia al final de cada
# artículo. No son texto de la Constitución y se cortan.
articles = {
    n: re.split(r" (?:nota|concordancias|jurisprudencia) ", text)[0]
    for n, text in articles.items()
}

# %% 2. Find deadlines and thresholds
deadlines = []
thresholds = []
for n, text in sorted(articles.items()):
    has_consequence = bool(consequence_pattern.search(text))
    for match in deadline_pattern.finditer(text):
        amount = match.group(1).strip()
        if amount in {"y", "un", "una"} or amount.startswith("y "):
            continue
        start = max(0, match.start() - 60)
        deadlines.append(
            {
                "articulo": n,
                "plazo": f"{amount} {match.group(2)}",
                "consecuencia_en_el_articulo": "sí" if has_consequence else "no",
                "contexto": text[start : match.end() + 40],
            }
        )
    for match in threshold_pattern.finditer(text):
        start = max(0, match.start() - 80)
        context = text[start : match.end() + 60]
        thresholds.append(
            {
                "articulo": n,
                "umbral": match.group(1).strip(),
                "asamblea": "sí" if "asamblea" in context else "no",
                "contexto": context,
            }
        )

# %% 3. Summarize
without = [d for d in deadlines if d["consecuencia_en_el_articulo"] == "no"]
logger.info(
    "%d plazos en %d artículos; %d plazos, en %d artículos, sin consecuencia escrita",
    len(deadlines),
    len({d["articulo"] for d in deadlines}),
    len(without),
    len({d["articulo"] for d in without}),
)
assembly = Counter(t["umbral"] for t in thresholds if t["asamblea"] == "sí")
logger.info(
    "%d umbrales; los de la Asamblea: %s", len(thresholds), dict(assembly.most_common())
)

# %% 4. Write outputs
for path, rows in [(deadline_path, deadlines), (threshold_path, thresholds)]:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
