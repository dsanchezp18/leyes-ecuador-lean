# ============================================================
# Cobertura del Código del Trabajo: cuenta los artículos del ledger por estado
# Author: Daniel Sanchez
# Purpose: Contar cuántos artículos del Código del Trabajo están formalizados,
#          sin regla, derogados o pendientes, y comprobar que cada artículo
#          formalizado tiene su archivo Lean y que ese archivo cita
#          el identificador exacto del artículo según el comparador.
# Inputs:  data/cobertura-codigo-trabajo.csv y data/verificacion-citas.csv
# Outputs: registro en la consola (logging); código de salida 1 si un
#          artículo formalizado no tiene archivo o no cita su artículo
# ============================================================

# %% 0. Setup
import csv
import logging
import sys
from pathlib import Path

from articulos_citas import verified_articles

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

# %% 3. Check formalized rows against the citations in the same module
modules = project_root / "LeyesEcuador" / "CodigoTrabajo"
verified = verified_articles(
    modules, project_root / "data/verificacion-citas.csv", "codigo-trabajo"
)

failures = []
for row in ledger:
    if row["estado"] != "formalizado":
        continue
    articulo = row["articulo"]
    archivo = row["archivo"].strip()
    path = project_root / archivo
    if path.parent != modules or not path.is_file():
        failures.append((articulo, f"archivo ausente: {archivo}"))
    elif (path.name, articulo) not in verified:
        failures.append((articulo, f"sin cita verificada en {archivo}"))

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
