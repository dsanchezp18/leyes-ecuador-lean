# ============================================================
# Reconstruir el texto vigente de la Constitución desde el Registro Oficial
# Author: Daniel Sanchez
# Purpose: Aplicar, en orden de fecha, cada instrucción de reforma publicada
#          en el Registro Oficial ("sustitúyase el numeral 1", "agréguese un
#          inciso") al texto original de 2008, y comparar el resultado,
#          artículo por artículo, con el texto vigente de Lexis. Cada
#          operación está en data/reformas-constitucion.csv con anclas de
#          texto: el tramo de 2008 que cambia y el tramo de la edición de
#          reforma que entra. El texto nuevo sale del Registro Oficial, nunca
#          de Lexis.
#          El texto de 2008 se lee del PDF por columnas (la página tiene dos)
#          para que ningún artículo quede partido entre columnas.
# Inputs:  data/raw/registro-oficial/constitucion-2008.pdf (pdftotext)
#          data/texto/constitucion-2008-*.txt (ediciones de reforma)
#          data/reformas-constitucion.csv
#          scripts/explicar_texto_vigente.py (secciones 0 y 1: texto vigente)
# Outputs: data/reconstruccion-constitucion.csv, una fila por artículo
#          data/texto/constitucion-reconstruida.txt (no se commitea)
# ============================================================

# %% 0. Setup
import csv
import difflib
import logging
import re
import subprocess
from itertools import groupby
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("reconstruir_constitucion")

project_root = Path(__file__).resolve().parent.parent
explainer_path = project_root / "scripts" / "explicar_texto_vigente.py"
original_pdf = (
    project_root / "data" / "raw" / "registro-oficial" / "constitucion-2008.pdf"
)
operations_path = project_root / "data" / "reformas-constitucion.csv"
text_dir = project_root / "data" / "texto"
output_path = project_root / "data" / "reconstruccion-constitucion.csv"
text_output_path = text_dir / "constitucion-reconstruida.txt"

last_article = 444

# Un título, capítulo o sección que queda al final de un artículo es el
# encabezado del siguiente: no es parte del artículo.
trailing_heading = re.compile(
    r"(?: (?:título|capítulo|sección) \S+(?: \S+){0,12})+$| disposiciones transitorias .*$"
)


def two_columns(page: str) -> str:
    """Una página de pdftotext -layout leída columna por columna. El corte va
    en medio del tramo más ancho de posiciones del tercio central donde menos
    líneas tienen texto: un espacio entre dos palabras de la columna
    izquierda también puede estar vacío en toda la página, pero es angosto."""
    lines = [
        line
        for i, line in enumerate(page.split("\n"))
        if not (i < 4 and "Octubre" in line)
    ]
    width = max((len(line) for line in lines), default=0)
    if width < 40:
        return page
    filled = {
        g: sum(1 for line in lines if len(line) > g and line[g] != " ")
        for g in range(width // 3, 2 * width // 3)
    }
    fewest = min(filled.values())
    runs = [
        [g for g, _ in run]
        for empty, run in groupby(filled.items(), key=lambda x: x[1] == fewest)
        if empty
    ]
    widest = max(runs, key=len)
    gutter = widest[len(widest) // 2]
    left = "\n".join(line[:gutter].strip() for line in lines)
    right = "\n".join(line[gutter:].strip() for line in lines)
    return left + "\n" + right


def find(phrase: str, text: str, start: int = 0) -> tuple[int, int]:
    """Posición de una frase completa (entre espacios) en un texto en palabras."""
    at = f" {text} ".find(f" {phrase} ", start)
    if at < 0:
        raise ValueError(f"no se encontró: {phrase}")
    return at, at + len(phrase)


def strip_heading(text: str) -> str:
    return trailing_heading.sub("", " " + text).strip()


# %% 1. Read inputs
explainer = explainer_path.read_text(encoding="utf-8")
namespace: dict = {"__file__": str(explainer_path)}
section_end = explainer.index("# %% 2. Explain")
setup = compile(explainer[:section_end], str(explainer_path), "exec")
exec(setup, namespace)  # noqa: S102
to_words = namespace["to_words"]
loose = namespace["loose"]
header_pattern = namespace["header_pattern"]
read_edition = namespace["read_edition"]
current = {n: strip_heading(t) for n, t in namespace["articles"].items()}
from_note = set(namespace["replaced"])

layout = subprocess.run(
    ["pdftotext", "-enc", "UTF-8", "-layout", str(original_pdf), "-"],
    capture_output=True,
    check=True,
).stdout.decode("utf-8")
original = (
    " "
    + to_words(
        header_pattern.sub(" ", "\n".join(two_columns(p) for p in layout.split("\f")))
    )
    + " "
)

# Artículos de 2008, en orden: cada uno va desde su encabezado hasta el del
# siguiente.
starts = []
position = 0
for n in range(1, last_article + 1):
    match = re.compile(rf" art {n} ").search(original, position)
    starts.append((n, match.start(), match.end()))
    position = match.end()
base = {}
for k, (n, _, end) in enumerate(starts):
    stop = starts[k + 1][1] if k + 1 < len(starts) else len(original)
    base[n] = strip_heading(original[end:stop].strip())

with operations_path.open(encoding="utf-8") as handle:
    operations = list(csv.DictReader(handle))
editions = {
    row["edicion"]: read_edition(text_dir / f"{row['edicion']}.txt")
    for row in operations
}

# %% 2. Apply the reforms
rebuilt = dict(base)
applied = {}
for op in sorted(operations, key=lambda r: r["fecha"]):
    n = int(op["articulo"])
    edition = editions[op["edicion"]]
    article = rebuilt[n]

    new = ""
    if op["desde_ro"]:
        first, _ = find(op["desde_ro"], edition)
        _, last = find(op["hasta_ro"], edition, first)
        new = edition[first:last].strip()
        # Cabeceras de página y erratas de lectura dentro del texto citado.
        for pair in filter(None, op["limpiar_ro"].split(";")):
            wrong, right = pair.split(">")
            new = " ".join(f" {new} ".replace(f" {wrong} ", f" {right} ").split())

    kind = op["operacion"]
    if kind == "sustituir_articulo":
        article = new
    elif kind == "agregar_al_final":
        article = f"{article} {new}"
    elif kind == "insertar_despues":
        _, after = find(op["hasta_2008"], article)
        article = f"{article[:after]} {new} {article[after:]}"
    elif kind in ("sustituir", "suprimir"):
        first, _ = find(op["desde_2008"], article)
        last = (
            find(op["hasta_2008"], article, first)[1]
            if op["hasta_2008"]
            else len(article)
        )
        article = f"{article[:first]} {new} {article[last:]}"
    rebuilt[n] = " ".join(article.split())
    applied.setdefault(n, []).append(f"{op['fecha'][:4]} {kind}")

# %% 3. Compare with the text in force
results = []
for n in range(1, last_article + 1):
    ours, theirs = rebuilt[n].split(), current[n].split()
    matcher = difflib.SequenceMatcher(None, ours, theirs, autojunk=False)
    changes = [c for c in matcher.get_opcodes() if c[0] != "equal"]
    if loose(rebuilt[n]) == loose(current[n]):
        status = "igual"
    elif n in from_note and (
        all(c[0] == "delete" for c in changes)
        or sorted(map(loose, ours)) == sorted(map(loose, theirs))
    ):
        # Lexis no consolida estos artículos: da en una nota el texto
        # reformado (Art. 86, solo los pasajes que cambian) o el texto que se
        # añade sin ubicarlo (Art. 158). Basta con que cada palabra de la nota
        # esté en la reconstrucción.
        status = "coincide con la nota de Lexis"
    else:
        status = "distinto"
    detail = "; ".join(
        f"{' '.join(ours[i1:i2]) or '(nada)'} -> {' '.join(theirs[j1:j2]) or '(nada)'}"
        for _, i1, i2, j1, j2 in changes[:3]
    )
    results.append(
        {
            "articulo": n,
            "reformas": " | ".join(applied.get(n, [])),
            "estado": status,
            "palabras_reconstruidas": len(ours),
            "palabras_vigentes": len(theirs),
            "diferencias": detail if status == "distinto" else "",
        }
    )

for status in ["igual", "coincide con la nota de Lexis", "distinto"]:
    numbers = [r["articulo"] for r in results if r["estado"] == status]
    logger.info("%-26s %3d", status, len(numbers))
logger.info(
    "reformados: %s",
    " ".join(f"{r['articulo']}({r['estado']})" for r in results if r["reformas"]),
)
for r in results:
    if r["estado"] == "distinto":
        logger.info("Art. %s: %s", r["articulo"], r["diferencias"][:160])

# %% 4. Write outputs
with output_path.open("w", newline="", encoding="utf-8") as handle:
    writer = csv.DictWriter(handle, fieldnames=list(results[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(results)
text_output_path.write_text(
    "\n\n".join(f"Art. {n}.- {rebuilt[n]}" for n in range(1, last_article + 1)) + "\n",
    encoding="utf-8",
)
