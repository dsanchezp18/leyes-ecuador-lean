# ============================================================
# Cobertura del Código del Trabajo: cuenta los artículos del ledger por estado
# Author: Daniel Sanchez
# Purpose: Contar cuántos artículos del Código del Trabajo están formalizados,
#          sin regla, derogados o pendientes, y comprobar que cada artículo
#          formalizado tiene su archivo Lean y que ese archivo cita
#          "Art. <articulo>".
# Inputs:  data/cobertura-codigo-trabajo.csv
# Outputs: registro en la consola (logging); código de salida 1 si un
#          artículo formalizado no tiene archivo o no cita su artículo
# ============================================================

# %% 0. Setup
import csv
import logging
import re
import sys
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("cobertura_codigo_trabajo")

project_root = Path(__file__).resolve().parent.parent
ledger_path = project_root / "data" / "cobertura-codigo-trabajo.csv"
states = ["formalizado", "sin_regla", "derogado", "pendiente"]

# %% 1. Read inputs
# Los ids de artículo son texto ("47.1", "innumerado-tras-152.4-1"): no se convierten.
with ledger_path.open(encoding="utf-8", newline="") as handle:
    ledger = list(csv.DictReader(handle))

# %% 2. Count the ledger
counts = {state: sum(row["estado"] == state for row in ledger) for state in states}
unknown = [row["articulo"] for row in ledger if row["estado"] not in states]

# %% 3. Check formalized rows: archivo exists and cites "Art. <articulo>"
# El límite (?!\d)(?!\.\d) evita que "Art. 4" coincida con "Art. 47" o "Art. 4.1".
failures = []
for row in ledger:
    if row["estado"] != "formalizado":
        continue
    articulo = row["articulo"]
    if articulo.startswith("innumerado-"):
        continue
    archivo = row["archivo"].strip()
    if not archivo:
        failures.append((articulo, "sin archivo"))
        continue
    path = project_root / archivo
    if not path.is_file():
        failures.append((articulo, f"no existe {archivo}"))
        continue
    pattern = re.compile(rf"Art\. {re.escape(articulo)}(?!\d)(?!\.\d)")
    if not pattern.search(path.read_text(encoding="utf-8")):
        failures.append((articulo, f"no cita Art. {articulo} en {archivo}"))

# %% 4. Write outputs
logger.info("Filas en el ledger: %d", len(ledger))
for state in states:
    logger.info("  %s: %d", state, counts[state])
if unknown:
    logger.error("Estados desconocidos en %s: %s", ledger_path.name, unknown)
logger.info("Formalizados con fallos: %d", len(failures))
for articulo, reason in failures:
    logger.error("  Art. %s: %s", articulo, reason)
if failures or unknown:
    sys.exit(1)
