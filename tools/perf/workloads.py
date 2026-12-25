from pathlib import Path

SIZE = 1 << 20
QUOTES = '"' * 3
SNIPPETS = {
    "names": "customer = account.owner.profile\n",
    "numbers": "values = [1, 0x1F, 3.14, 1e-9, 2j, 1_000]\n",
    "strings": "label = \"plain text\" 'and more'\n",
    "docstrings": f"def f():\n    {QUOTES}Summary line.\n\n" + "    A longer line of ordinary text.\n" * 8 + f"    {QUOTES}\n",
    "unicode": "größe = 'naïve café 東京'  # приклад\n",
    "fstrings": "text = f\"{name!r:>{width}} of {total:.2f}\"\n",
    "comments": "# A comment line with several ordinary words in it.\npass\n",
    "calls": "result = send(first, second, *rest, key=value, **options)\n",
    "operators": "total = a + b * c - d / e if a < b and c != d else -f\n",
    "parentheses": "x = " + "(" * 30 + "y" + ")" * 30 + "\n",
    "blocks": "def f(a, b=1):\n    for x in a:\n        if x:\n            return b\n    return None\n",
}


def source(snippet: str) -> str:
    return snippet * (SIZE // len(snippet.encode()) + 1)


def write(folder: Path) -> dict[str, Path]:
    paths = {}
    for name, snippet in SNIPPETS.items():
        path = folder / f"{name}.py"
        path.write_text(source(snippet), encoding="utf-8")
        paths[name] = path
    return paths
