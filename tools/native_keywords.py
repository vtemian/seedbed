import re


def slots(spec):
    entries = spec.split("keywords = ", 1)[1].split("abbrev pub text", 1)[0]
    pairs = re.findall(r'\(codes "([A-Za-z]+)", (Kw[A-Za-z]+)\)', entries)
    if not pairs or " ".join(entries.split()) != "[ " + ", ".join(
        f'(codes "{word}", {kind})' for word, kind in pairs
    ) + " ]":
        raise ValueError("unexpected keyword table")
    rows = [(0, "Name", bytes(8))] * 128
    for word, kind in pairs:
        encoded = word.encode("ascii")
        if not 2 <= len(encoded) <= 8:
            raise ValueError(f"invalid keyword length for {word}")
        index = (encoded[0] + encoded[-1] + 19 * len(encoded)) % len(rows)
        if rows[index][0]:
            raise ValueError(f"keyword slot collision at {index} for {word}")
        rows[index] = (len(encoded), kind, encoded.ljust(8, b"\0"))
    return rows


def certificate(spec):
    rows = slots(spec)
    items = ",\n    ".join(f"({n}, rt.token-TokenKind.{kind}, [ {', '.join(map(str, raw))} ])"
                           for n, kind, raw in rows)
    checks = "((refl, refl),\n    " * len(rows) + "refl" + ")" * len(rows)
    return f"""use Rattle.seedbed_python.types as rt
from Rattle.seedbed_python.specs.KeywordSlots use Row, Valid
from RattleGenerated.Prelude use List, [], ◌∷◌
from std.Path use refl

abbrev pub rows : List Row
rows = [
    {items}
]

pub checked : Valid 0 rows
checked = {checks}
"""
