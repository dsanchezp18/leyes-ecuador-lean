# ============================================================
# Cobertura de la Constitución: cuenta los artículos 1 a 444 por estado
# Author: Daniel Sanchez
# Purpose: Contar cuántos artículos de la Constitución están formalizados,
#          sin regla o pendientes, y comprobar que cada artículo formalizado
#          aparece en el texto que cita su módulo (articulo_encontrado en
#          data/verificacion-citas.csv).
# Inputs:  data/cobertura-constitucion.csv
#          data/verificacion-citas.csv
# Outputs: registro en la consola (logging); código de salida 1 si un
#          artículo falta, se repite, tiene estado desconocido o carece de cita
# ============================================================

# %% 0. Setup
import csv
import logging
import sys
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("cobertura_constitucion")

project_root = Path(__file__).resolve().parent.parent
ledger_path = project_root / "data" / "cobertura-constitucion.csv"
citas_path = project_root / "data" / "verificacion-citas.csv"
states = ["formalizado", "sin_regla", "pendiente"]

# %% 1. Read inputs
with ledger_path.open(encoding="utf-8", newline="") as handle:
    ledger = list(csv.DictReader(handle))

with citas_path.open(encoding="utf-8", newline="") as handle:
    citas = [
        row for row in csv.DictReader(handle) if row["norma"] == "constitucion-2008"
    ]

found_in_citas = {
    (row["archivo"], number)
    for row in citas
    if row["en_vigente"] == "sí" and row["en_articulo_citado"] == "sí"
    for number in set(row["articulo_encontrado"].split())
    & set(row["articulos_citados"].split())
}

# %% 2. Count the ledger
numbers = [row["articulo"] for row in ledger]
complete = numbers == [str(n) for n in range(1, 445)]
unknown = [(r["articulo"], r["estado"]) for r in ledger if r["estado"] not in states]
counts = {state: sum(row["estado"] == state for row in ledger) for state in states}

# %% 3. Check formalized rows against the quote check
missing = []
modules = project_root / "LeyesEcuador" / "Constitucion"
for row in ledger:
    if row["estado"] != "formalizado":
        continue
    names = row["archivo"].split()
    if not names or any(
        not (modules / name).is_file() or (name, row["articulo"]) not in found_in_citas
        for name in names
    ):
        missing.append(row["articulo"])

# %% 4. Write outputs
logger.info("Artículos en el ledger: %d (1 a 444 completos: %s)", len(ledger), complete)
for state in states:
    logger.info("  %s: %d", state, counts[state])
logger.info("Formalizados sin cita en articulo_encontrado: %d", len(missing))
if not complete:
    logger.error("Se espera una fila por artículo del 1 al 444, en orden.")
if unknown:
    logger.error("Estados desconocidos por artículo: %s", unknown)
if missing:
    logger.error("Artículos formalizados fuera del texto citado: %s", missing)
if not complete or unknown or missing:
    sys.exit(1)
