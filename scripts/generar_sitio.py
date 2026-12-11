# ============================================================
# Página web del proyecto
# Author: Daniel Sanchez
# Purpose: Llenar la plantilla de la página con los datos del proyecto:
#          estado de cada artículo de la Constitución, número de citas
#          verificadas por artículo e interpretaciones registradas.
# Inputs:  sitio/plantilla.html
#          data/cobertura-constitucion.csv
#          data/verificacion-citas.csv
#          docs/interpretaciones.md
# Outputs: sitio/index.html
# ============================================================

# %% 0. Setup
import csv
import json
import logging
from collections import Counter
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("generar_sitio")

project_root = Path(__file__).resolve().parent.parent
template_path = project_root / "sitio" / "plantilla.html"
ledger_path = project_root / "data" / "cobertura-constitucion.csv"
citas_path = project_root / "data" / "verificacion-citas.csv"
interpretations_path = project_root / "docs" / "interpretaciones.md"
output_path = project_root / "sitio" / "index.html"

# %% 1. Read inputs
template = template_path.read_text(encoding="utf-8")

with ledger_path.open(encoding="utf-8", newline="") as handle:
    ledger = list(csv.DictReader(handle))

with citas_path.open(encoding="utf-8", newline="") as handle:
    citas = list(csv.DictReader(handle))

interpretation_lines = interpretations_path.read_text(encoding="utf-8").splitlines()

# %% 2. Prepare data

# Una cita cuenta para cada artículo en el que se encontró.
constitution_quotes = [row for row in citas if row["norma"] == "constitucion-2008"]
quotes_by_article = Counter(
    int(number)
    for row in constitution_quotes
    for number in row["articulo_encontrado"].split()
)

articles = [
    {
        "n": int(row["articulo"]),
        "estado": row["estado"],
        "archivo": row["archivo"],
        "nota": row["nota"],
        "citas": quotes_by_article[int(row["articulo"])],
    }
    for row in ledger
]

# Las filas de la tabla de interpretaciones empiezan con "| I-".
interpretations = [
    dict(zip(["id", "norma", "decision", "estado"], cells, strict=True))
    for line in interpretation_lines
    if line.startswith("| I-")
    for cells in [[cell.strip() for cell in line.strip().strip("|").split("|")]]
]

summary = {
    "articulos": len(articles),
    "formalizados": sum(a["estado"] == "formalizado" for a in articles),
    "sin_regla": sum(a["estado"] == "sin_regla" for a in articles),
    "citas": len(constitution_quotes),
    "citas_vigentes": sum(row["en_vigente"] == "sí" for row in constitution_quotes),
    "interpretaciones": len(interpretations),
    "abiertas": sum(i["estado"] == "Abierta" for i in interpretations),
}

# %% 3. Fill the template
data_json = json.dumps(
    {"resumen": summary, "articulos": articles, "interpretaciones": interpretations},
    ensure_ascii=False,
)
page = template.replace("{{DATOS}}", data_json.replace("</", "<\\/"))
for key, value in summary.items():
    page = page.replace("{{" + key + "}}", str(value))

# %% 4. Write outputs
output_path.write_text(page, encoding="utf-8")
logger.info(
    "sitio/index.html: %d artículos, %d citas, %d interpretaciones",
    summary["articulos"],
    summary["citas"],
    summary["interpretaciones"],
)
