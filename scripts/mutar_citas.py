# ============================================================
# Prueba de mutación del verificador de citas
# Author: Daniel Sanchez
# Purpose: Comprobar que comparar_citas.py detecta una cita alterada. Toma
#          cada cita de los módulos de la Constitución, le aplica un cambio
#          pequeño (quitar una palabra, invertir dos, negar, cambiar un
#          número, atribuirla al artículo siguiente) y la vuelve a buscar con
#          las mismas reglas. Una mutación que el verificador no detecta
#          "sobrevive": o el cambio produce otro texto que también está en la
#          Constitución, o el verificador tiene un punto ciego.
# Inputs:  scripts/comparar_citas.py (secciones 0 a 2: textos y citas)
# Outputs: data/mutacion-citas.csv, una fila por mutación
# ============================================================

# %% 0. Setup
import csv
import logging
import re
from collections import Counter
from pathlib import Path

from articulos_citas import cited_articles

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("mutar_citas")

project_root = Path(__file__).resolve().parent.parent
checker_path = project_root / "scripts" / "comparar_citas.py"
output_path = project_root / "data" / "mutacion-citas.csv"

norm = "constitucion-2008"

# Pares de números escritos en letras: cambiar uno por otro altera la regla.
number_swaps = {
    "uno": "dos",
    "dos": "tres",
    "tres": "cuatro",
    "cuatro": "cinco",
    "cinco": "seis",
    "seis": "siete",
    "siete": "ocho",
    "ocho": "nueve",
    "nueve": "diez",
    "diez": "once",
    "quince": "veinte",
    "veinte": "treinta",
    "treinta": "cuarenta",
    "cuarenta": "cincuenta",
    "noventa": "cien",
    "mitad": "tercera",
    "tercera": "cuarta",
    "terceras": "cuartas",
    "mayoría": "minoría",
    "mil": "cien",
}


def mutants(words: str) -> list[tuple[str, str]]:
    """Mutaciones de una cita en palabras, con el nombre del operador."""
    tokens = words.split()
    middle = len(tokens) // 2
    out = [
        ("quitar_palabra", " ".join(tokens[:middle] + tokens[middle + 1 :])),
        (
            "invertir_palabras",
            " ".join(
                tokens[: middle - 1]
                + [tokens[middle], tokens[middle - 1]]
                + tokens[middle + 1 :]
            ),
        ),
        ("negar", " ".join(tokens[:middle] + ["no"] + tokens[middle:])),
    ]
    numbers = [i for i, t in enumerate(tokens) if t in number_swaps]
    if numbers:
        i = numbers[0]
        out.append(
            (
                "cambiar_numero",
                " ".join(tokens[:i] + [number_swaps[tokens[i]]] + tokens[i + 1 :]),
            )
        )
    return out


# %% 1. Read inputs
# Las secciones 0 a 2 del verificador leen los textos y juntan las citas. Se
# ejecutan tal cual, para que la prueba use exactamente las mismas reglas.
checker = checker_path.read_text(encoding="utf-8")
namespace: dict = {"__file__": str(checker_path)}
exec(compile(checker[: checker.index("# %% 3.")], str(checker_path), "exec"), namespace)  # noqa: S102
sources = namespace["sources"][norm]
quotes = [q for q in namespace["quotes"] if q[1] == norm and q[3] in sources["vigente"]]

# %% 2. Mutate each quote
rows = []
for file_name, _, line, words, comment, header_text in quotes:
    claimed = cited_articles(comment) or cited_articles(header_text)
    for operator, mutant in mutants(words):
        if mutant == words:
            continue
        rows.append(
            {
                "archivo": file_name,
                "linea": line,
                "operador": operator,
                "detectada": "no" if mutant in sources["vigente"] else "sí",
                "mutacion": mutant[:120],
            }
        )

    # Atribuir la cita al artículo siguiente: el verificador debe notar que
    # no está en el artículo que dice el comentario.
    body = re.sub(r"^art \d+ ", "", words)
    found = {n for n, text in sources["articulos"].items() if body in text}
    if found & claimed:
        wrong = {n + 1 for n in claimed} - found
        rows.append(
            {
                "archivo": file_name,
                "linea": line,
                "operador": "otro_articulo",
                "detectada": "no" if found & wrong else "sí",
                "mutacion": " ".join(map(str, sorted(wrong))),
            }
        )

# %% 3. Summarize
by_operator = Counter((r["operador"], r["detectada"]) for r in rows)
for operator in sorted({r["operador"] for r in rows}):
    killed = by_operator[(operator, "sí")]
    total = killed + by_operator[(operator, "no")]
    logger.info("%-18s %4d de %4d detectadas", operator, killed, total)

# %% 4. Write outputs
with output_path.open("w", newline="", encoding="utf-8") as handle:
    writer = csv.DictWriter(handle, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)

logger.info(
    "%d citas, %d mutaciones, %d detectadas, %d sobreviven",
    len(quotes),
    len(rows),
    sum(r["detectada"] == "sí" for r in rows),
    sum(r["detectada"] == "no" for r in rows),
)
