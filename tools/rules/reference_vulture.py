from __future__ import annotations

import ast
import json
import re
import sys
import tokenize
from pathlib import Path

from vulture.core import Vulture

MIN_CONFIDENCE = 60
TYPE_COMMENT = re.compile(r"# type:")


def text_of(path: Path) -> str | None:
    try:
        with tokenize.open(path) as file:
            text = file.read()
        ast.parse(text)
    except (SyntaxError, ValueError, RecursionError):
        return None
    return text


def without_false_type_comments(text: str) -> str:
    try:
        ast.parse(text, type_comments=True)
    except SyntaxError:
        return TYPE_COMMENT.sub("# kind:", text)
    return text


def main() -> int:
    root = Path(sys.argv[1]).resolve()
    listed = [root / line for line in sys.stdin.read().splitlines()]
    texts = {path: text_of(path) for path in listed}
    scanner = Vulture()
    for path, text in texts.items():
        if text is not None:
            scanner.scan(without_false_type_comments(text), filename=path)
    scanner.scavenge([])
    unused = scanner.get_unused_code(min_confidence=MIN_CONFIDENCE)
    rows = [(item.filename.relative_to(root).as_posix(), item.first_lineno, item.message) for item in unused]
    unread = [path.relative_to(root).as_posix() for path, text in texts.items() if text is None]
    print(json.dumps({"rows": rows, "unread": sorted(unread)}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
