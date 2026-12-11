# ============================================================
# Explicar el texto vigente de la Constitución con el Registro Oficial
# Author: Daniel Sanchez
# Purpose: Comprobar que cada artículo del texto vigente (copia de Lexis)
#          sale del texto publicado en el Registro Oficial: el original de
#          2008 más las reformas. El texto de cada artículo se parte en
#          tramos de seis palabras seguidas, y cada tramo se busca primero en
#          el texto de 2008 y luego en las ediciones de reforma. Un tramo que
#          no está en ninguna fuente es un cambio que el Registro Oficial no
#          respalda: una corrección de Lexis, una errata o una reforma que
#          falta en data/ediciones.csv. También se buscan, al revés, los
#          tramos del texto de 2008 que ya no están en el vigente: sin una
#          reforma que los quite, faltan en Lexis.
#          Lexis agrega notas y concordancias (con la jurisprudencia): se cortan. Del
#          texto del Registro Oficial se quitan las cabeceras de página.
# Inputs:  scripts/comparar_citas.py (secciones 0 y 1: texto vigente)
#          data/texto/constitucion-2008*.txt, data/ediciones.csv
# Outputs: data/texto-vigente-explicado.csv, una fila por artículo
# ============================================================

# %% 0. Setup
import csv
import logging
import re
import unicodedata
from itertools import groupby
from pathlib import Path

logging.basicConfig(level=logging.INFO, format="%(message)s")
logger = logging.getLogger("explicar_texto_vigente")

project_root = Path(__file__).resolve().parent.parent
checker_path = project_root / "scripts" / "comparar_citas.py"
text_dir = project_root / "data" / "texto"
editions_path = project_root / "data" / "ediciones.csv"
output_path = project_root / "data" / "texto-vigente-explicado.csv"

norm = "constitucion-2008"
last_article = 444
span_words = 6

# Cabeceras de página del Registro Oficial ("Registro Oficial No 449 --
# Lunes 20 de Octubre del 2008 -- 5"), marcas de página de extraer_texto.py
# y líneas que son solo un número o una fecha.
header_pattern = re.compile(
    r"^.{0,40}Registro\s+Oficial.{0,80}\d{4}.{0,20}$"
    r"|^=== página .*===$"
    r"|^\s*\d{1,3}\s*$"
    r"|^\s*(?:Lunes|Martes|Miércoles|Jueves|Viernes|Sábado|Domingo)\s+\d+\s+de\s+\w+\s+de(?:l)?\s+\d{4}\s*$",
    flags=re.IGNORECASE | re.MULTILINE,
)


def loose(words: str) -> str:
    """Palabras sin tildes, sin números sueltos y sin espacios: así "decreto
    ley" y "decretoley", o "unicamente" y "únicamente", cuentan igual."""
    words = unicodedata.normalize("NFD", words)
    words = "".join(c for c in words if unicodedata.category(c) != "Mn")
    return "".join(t for t in words.split() if not t.isdigit())


def spans(words: str) -> list[str]:
    """Tramos de seis palabras seguidas."""
    tokens = words.split()
    return [
        " ".join(tokens[i : i + span_words])
        for i in range(len(tokens) - span_words + 1)
    ]


# %% 1. Read inputs
checker = checker_path.read_text(encoding="utf-8")
namespace: dict = {"__file__": str(checker_path)}
exec(compile(checker[: checker.index("# %% 2.")], str(checker_path), "exec"), namespace)  # noqa: S102
to_words = namespace["to_words"]
current = namespace["sources"][norm]

# Texto vigente por artículo, sin las notas de Lexis. En los Arts. 79, 86 y
# 158 Lexis deja el texto anterior como cuerpo del artículo y pone el texto
# reformado en 2024 dentro de una nota ("cuyo texto se describe a
# continuación"): ahí se toma el texto de la nota.
notes = r" (?:nota|concordancias) "
replaced_in_note = "cuyo texto se describe a continuación"
articles = {}
replaced = []
for n, text in current["articulos"].items():
    if n > last_article:
        continue
    if replaced_in_note in text:
        after = text[text.index(replaced_in_note) :]
        heading = f" art {n} "
        added = " lo siguiente "
        if heading in after:
            text = after[after.index(heading) + len(heading) :]
            replaced.append(n)
        elif added in after:
            # Art. 158: la nota trae solo la instrucción ("añadiendo, después
            # del segundo inciso, lo siguiente") y el texto que se añade.
            body = re.split(notes, text)[0]
            text = body + " " + after[after.index(added) + len(added) :]
            replaced.append(n)
    articles[n] = re.split(notes, text)[0]
current_text = " ".join(articles.values())


def read_edition(path: Path) -> str:
    """Texto de una edición del Registro Oficial, en palabras y sin cabeceras."""
    return to_words(header_pattern.sub(" ", path.read_text(encoding="utf-8")))


original = read_edition(text_dir / f"{norm}.txt")
original_loose = loose(original)

# Ediciones de reforma, por estado: las vigentes explican el texto actual;
# la anulada no debería explicar nada.
with editions_path.open(encoding="utf-8") as handle:
    rows = [
        r for r in csv.DictReader(handle) if r["norma"] == norm and r["rol"] != "base"
    ]
reforms = {"vigente": {}, "anulada": {}}
for row in rows:
    # La resolución de anulación de 2019 cita artículos pero no los cambia.
    if row["rol"] == "anulacion":
        continue
    status = "anulada" if row["rol"] == "enmienda-anulada" else "vigente"
    for path in sorted(text_dir.glob(f"{norm}-{row['rol']}-{row['fecha']}-*.txt")):
        reforms[status][path.stem] = read_edition(path)
reforms_loose = loose(" ".join(reforms["vigente"].values()))

# %% 2. Explain each article
# Una palabra del texto vigente está respaldada si algún tramo que la
# contiene está en una fuente. Así un tramo que junta dos pasajes (el final
# de un numeral y el comienzo del siguiente, que en 2008 quedaron en otra
# columna) no cuenta como diferencia: sus palabras ya están respaldadas por
# otros tramos.
results = []
for n, text in sorted(articles.items()):
    tokens = text.split()
    source_of = [""] * len(tokens)
    by_reform = set()
    by_annulled = set()
    for i, span in enumerate(spans(text)):
        if span in original:
            found = "2008"
        elif sources := [s for s, words in reforms["vigente"].items() if span in words]:
            found = "reforma"
            by_reform |= set(sources)
        elif annulled := [
            s for s, words in reforms["anulada"].items() if span in words
        ]:
            found = "anulada"
            by_annulled |= set(annulled)
        elif loose(span) in original_loose or loose(span) in reforms_loose:
            found = "forma"
        else:
            continue
        for j in range(i, i + span_words):
            if source_of[j] in {"", "forma"}:
                source_of[j] = found
    unsupported = [t for t, src in zip(tokens, source_of, strict=True) if not src]
    runs = [
        " ".join(t for t, _ in group)
        for missing, group in groupby(
            zip(tokens, source_of, strict=True), key=lambda x: not x[1]
        )
        if missing
    ]
    if by_annulled:
        status = "texto anulado"
    elif unsupported:
        status = "texto sin fuente"
    elif by_reform:
        status = "explicado por reforma"
    elif "forma" in source_of:
        status = "solo forma"
    else:
        status = "como en 2008"
    results.append(
        {
            "articulo": n,
            "estado": status,
            "palabras": len(tokens),
            "palabras_sin_fuente": len(unsupported),
            "reformas": " ".join(sorted(by_reform)),
            "anuladas": " ".join(sorted(by_annulled)),
            "texto_sin_fuente": " / ".join(runs)[:200],
        }
    )

# Al revés: palabras del original de 2008 que no están en el texto vigente,
# con la misma regla de cobertura. Se quitan antes los títulos de capítulo
# y sección, que el Registro Oficial pone en el texto y Lexis también, pero
# en otra posición, y lo que sigue a las disposiciones transitorias.
heading_pattern = re.compile(
    r"^\s*(?:T[ÍI]TULO|CAP[ÍI]TULO|SECCI[ÓO]N)\b.*$", flags=re.IGNORECASE | re.MULTILINE
)
original_raw = (text_dir / f"{norm}.txt").read_text(encoding="utf-8")
original_raw = heading_pattern.sub(" ", header_pattern.sub(" ", original_raw))
# El índice del Registro Oficial también nombra las transitorias: se corta
# en la última mención, la del texto.
transitional = list(re.finditer(r"DISPOSICIONES\s+TRANSITORIAS", original_raw))
original_raw = original_raw[: transitional[-1].start()]
original_articles = namespace["split_articles"](original_raw)
current_loose = loose(current_text)
for row in results:
    tokens = original_articles.get(row["articulo"], "").split()
    kept = [False] * len(tokens)
    for i, span in enumerate(spans(" ".join(tokens))):
        if span in current_text or loose(span) in current_loose:
            for j in range(i, i + span_words):
                kept[j] = True
    runs = [
        " ".join(t for t, _ in group)
        for dropped, group in groupby(
            zip(tokens, kept, strict=True), key=lambda x: not x[1]
        )
        if dropped
    ]
    row["palabras_2008_ausentes"] = sum(not k for k in kept)
    row["texto_2008_ausente"] = " / ".join(runs)[:200]

# %% 3. Summarize
statuses = [
    "como en 2008",
    "solo forma",
    "explicado por reforma",
    "texto sin fuente",
    "texto anulado",
]
for status in statuses:
    numbers = [r["articulo"] for r in results if r["estado"] == status]
    logger.info("%-22s %3d", status, len(numbers))
logger.info(
    "con texto de 2008 ausente (8 palabras o más): %s",
    " ".join(
        f"{r['articulo']}({r['palabras_2008_ausentes']})"
        for r in results
        if r["palabras_2008_ausentes"] >= 8
    ),
)
logger.info("texto vigente tomado de una nota de Lexis: %s", replaced)
logger.info(
    "explicados por reforma: %s",
    " ".join(
        str(r["articulo"]) for r in results if r["estado"] == "explicado por reforma"
    ),
)
logger.info(
    "texto sin fuente: %s",
    " ".join(
        f"{r['articulo']}({r['palabras_sin_fuente']})"
        for r in results
        if r["estado"] == "texto sin fuente"
    ),
)

# %% 4. Write outputs
with output_path.open("w", newline="", encoding="utf-8") as handle:
    writer = csv.DictWriter(handle, fieldnames=list(results[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(results)
