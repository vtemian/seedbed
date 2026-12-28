"""Generate the opt-in Rattle Python benchmark package from the checked runtime."""

import argparse
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

sys.path.insert(0, str(HERE.parent))

import port_runtime
from link_rattle import replace_once
from packed.access import by_value
from packed.batch import batch
from packed.declarations import pack_declarations
from packed.direct import direct_writes
from packed.expressions import pack_expressions
from packed.keywords import pack_keywords
from packed.nodes import pack_nodes
from packed.statements import pack_statements
from packed.tokens import pack_tokens


def section(text, start, end, new):
    """Replace one whole region only while both anchors and their order still hold."""
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f"expected unique anchors {start!r}, {end!r}")
    i = text.index(start)
    j = text.index(end, i + len(start))
    return text[:i] + new + text[j:]


def pack_memo(package):
    parser = package / "src/parser.rt"
    text = parser.read_text()
    text = section(text, "#[inline]\n\nfn memo_get(", "#[inline]\nfn remember(",
                   (HERE / "memo.rt").read_text() + "\n")
    for old, new in [
        ("slots: [MemoSlot; 2],\n    extra: u32,", "slots: [u32; 2],"),
        ("slots: [MemoSlot; 12],", "slots: [MemoSlot; 14],"),
        ("slots: [EMPTY_SLOT; 2],\n        extra: 0,", "slots: [0; 2],"),
        ("extra: Vec::with_capacity(count / 4)", "extra: Vec::with_capacity(count / 16)"),
        ("slots: [EMPTY_SLOT; 12]", "slots: [EMPTY_SLOT; 14]"),
        ("size_of::<MemoRow>(), 20", "size_of::<MemoRow>(), 8"),
        ("size_of::<ExtraRow>(), 12 *", "size_of::<ExtraRow>(), 14 *"),
        ("memo_rows_keep_independent_eight_byte_slots", "memo_rows_keep_independent_slots"),
    ]:
        text = replace_once(text, old, new)
    text = section(text, "        assert_eq!(row.extra, 0);", "        let limit = super::action::widen(super::END_LIMIT);",
                   """        for code in row.slots {
            assert_eq!(code, 0);
            assert!(matches!(super::unpack_direct(code, 0), Memo::Unknown));
        }
""")
    anchor = "    #[test]\n    fn extra_rows_are_allocated_once_per_position_on_first_write()"
    parser.write_text(replace_once(text, anchor, (HERE / "memo_tests.rt").read_text() + "\n" + anchor))


def generate(package):
    inputs = {path: body.encode() for path, body, _ in port_runtime.sources()}
    port_runtime.erased_package(inputs, package)
    # Erase the two test wrappers' totality claims along with the parser contracts.
    # The grammar tests still invoke their original bodies on every example.
    dispatch = package / "tests/dispatch.rt"
    text = dispatch.read_text()
    for name in ("pipeline", "run"):
        signature = f"    fn {name}("
        text = replace_once(text, "    #[total]\n" + signature, signature)
    dispatch.write_text(text)
    pack_memo(package)
    by_value(package)
    pack_nodes(package)
    direct_writes(package)
    pack_expressions(package)
    pack_statements(package)
    pack_declarations(package)
    pack_tokens(package)
    batch(package)
    pack_keywords(package)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--name", default="packed", help="new package name under rattle/")
    args = parser.parse_args()
    if not re.fullmatch(r"packed(?:_[a-z0-9_]+)?", args.name):
        parser.error("use packed or a name beginning with packed_")
    target = port_runtime.SOURCE.parents[1] / args.name
    if target.exists() or target.is_symlink():
        parser.error(f"{target} already exists, choose another --name")
    with tempfile.TemporaryDirectory(dir=target.parent) as temp:
        package = Path(temp) / args.name
        package.mkdir()
        generate(package)
        package.rename(target)
    print(f"Generated {target}")


if __name__ == "__main__":
    main()
