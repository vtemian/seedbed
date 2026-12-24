from __future__ import annotations

from pathlib import Path

import layout_header
import layout_proof
import layout_rust
from layout_model import inventory, load, require
from layout_outputs import PARSER, PROOFS, SPEC, main


HERE = Path(__file__).resolve().parent


def outputs(root, export):
    layouts, roles, rows = load(export, root / PARSER / "full.rs", HERE / "variants.map")
    parent = PARSER / "full/check_view.rs"
    contents = (root / parent).read_text(encoding="utf-8")
    require("mod layouts;" in contents and "layouts::direct(n, slot)" in contents,
            "Apply the check_view wiring before generating layouts")
    dest = {
        parent: layout_rust.install_tags(contents, layouts),
        PARSER / "full/check_view/layouts.rs": layout_rust.render(rows),
        SPEC / "CheckRoles.lean": layout_header.role_code(layouts, roles),
        PROOFS / "FullCheckTags.lean": layout_header.tags(layouts),
    }
    for module, content in layout_proof.bridge(rows).items():
        dest[PROOFS / (module + ".lean")] = content
    return dest, inventory(rows)


if __name__ == "__main__":
    main(outputs)
