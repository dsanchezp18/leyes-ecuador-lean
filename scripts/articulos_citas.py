# ============================================================
# Identificadores de artículos para el comparador de citas
# Inputs: texto del Código del Trabajo y comentarios Lean
# Outputs: texto por identificador y referencias del comentario
# ============================================================
import re

# El consolidado usa tres grafías para los artículos sin número.
heading_pattern = re.compile(
    r"\bArt\. (?:(\d+(?:\.\d+)?)\.|\(\.\.\.\)\.|\.\.\.(?:\s*\.)?)\s?-"
)
unnumbered_id = re.compile(r"\binnumerado-tras-\d+(?:\.\d+)?-\d+\b")


def split_labor_articles(text: str) -> dict[str, str]:
    """Conserva los identificadores del ledger y la tolerancia de cinco artículos."""
    articles = {}
    current = "0"
    base = 0
    ordinal = 0
    start = 0
    key = None
    for match in heading_pattern.finditer(text):
        heading = match[1]
        if heading:
            number = int(heading.partition(".")[0])
            if not base <= number <= base + 5:
                # Una referencia de una nota no abre otro artículo.
                continue
            current = heading
            base = number
            ordinal = 0
            next_key = current
        else:
            ordinal += 1
            next_key = f"innumerado-tras-{current}-{ordinal}"
        if key is not None:
            articles[key] = articles.get(key, "") + " " + text[start : match.start()]
        key = next_key
        start = match.end()
    if key is not None:
        articles[key] = articles.get(key, "") + " " + text[start:]
    return articles


def cited_articles(text: str, *, labor: bool = False) -> set[str] | set[int]:
    """En la Constitución 77.1 es un numeral. En el Código 152.1 es un artículo."""
    if labor and (explicit := unnumbered_id.findall(text)):
        return set(explicit)
    listings = re.findall(r"Arts?\.\s*((?:\d+(?:\.\d+)?(?:,\s*|\s+y\s+)?)+)", text)
    ids = {n for listing in listings for n in re.findall(r"\d+(?:\.\d+)?", listing)}
    if labor:
        return ids
    return {int(n.partition(".")[0]) for n in ids}


def article_order(key: str | int) -> tuple[int, ...]:
    """Orden numérico al escribir las listas de coincidencias en el CSV."""
    return tuple(int(n) for n in re.findall(r"\d+", str(key)))


# Citas de menos de cinco palabras ("durante el día") no identifican un
# artículo y se dejan fuera.
min_words = 5


def to_words(text: str) -> str:
    """Texto en minúsculas, sin puntuación ni cortes de palabra."""
    text = re.sub(r"-\s*\n\s*", "", text.lower())
    return " ".join(re.findall(r"[0-9a-záéíóúñü]+", text))


def collect_quotes(source: str):
    """Extrae las citas de un módulo sin depender de los PDF del proyecto."""
    header = re.search(r"/-!.*?-/", source, flags=re.DOTALL)
    header_text = header.group(0) if header else ""
    for comment in re.finditer(r"/-.*?-/", source, flags=re.DOTALL):
        start_line = source[: comment.start()].count("\n") + 1
        body = comment.group(0)

        # Bloques de líneas que empiezan con "> ", y frases entre comillas.
        blocks = re.finditer(r"(?:^> .*\n?)+", body, flags=re.MULTILINE)
        inline = re.finditer(r'"([^"]+)"', body)
        for match in list(blocks) + list(inline):
            text = re.sub(r"^> ", "", match.group(0), flags=re.MULTILINE).strip('"')
            line = start_line + body[: match.start()].count("\n")
            for fragment in re.split(r"\[\.\.\.\]|\[…\]", text):
                words = to_words(fragment)
                if len(words.split()) >= min_words:
                    yield line, words, body, header_text


def labor_claims(comment: str, header: str) -> set[str]:
    return cited_articles(comment, labor=True) or cited_articles(header, labor=True)
