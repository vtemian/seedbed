"""Emit selected short nodes without first constructing a full Node."""

import re

from link_rattle import replace_once
from packed.access import edit

READY = """
#[inline]
pub(super) fn finish_ready(
    state: &mut Parser,
    kind: crate::tree::ShortKind,
    start: usize,
    end: usize,
) -> Step<NodeId> {
    let range = node_range(state, start, end);
    let node = state.arena.push_ready(kind, range)?;
    matched(node, end)
}
"""

STATEMENTS = {
    "Assign": ("targets", "value"),
    "AnnAssign": ("target", "annotation", "value", "simple"),
    "AugAssign": ("target", "op", "value"),
    "Assert": ("test", "msg"),
    "Raise": ("exc", "cause"),
    "Delete": ("targets",),
    "Global": ("names",),
    "Nonlocal": ("names",),
    "TypeAlias": ("name", "type_params", "value"),
    "If": ("test", "body", "orelse"),
    "While": ("test", "body", "orelse"),
}

DIRECT = {
    "Call": ("func", "args", "keywords"),
    "BinOp": ("left", "op", "right"),
    "Compare": ("left", "ops", "comparators"),
    "UnaryOp": ("op", "operand"),
    "Subscript": ("value", "slice", "ctx"),
    **STATEMENTS,
}


def leaves(src):
    src = replace_once(src, """    let kind = NodeKind::Expr(Expr::Name { id: range, ctx });
    state.arena.push(Node { kind, range })""", """    state.arena.push_ready(crate::tree::ShortKind::Name(ctx), range)""")
    src = replace_once(src, """    let kind = NodeKind::Expr(Expr::Constant { value, kind: None });
    let node = state.arena.push(Node { kind, range })?;""",
               """    let node = state.arena.push_ready(crate::tree::ShortKind::Constant(value.kind), range)?;""")
    marker = "    let kind = NodeKind::Expr(Expr::Constant {\n        value: literal,"
    return replace_once(src, marker, """    if matches!(unicode, None) {
        return state.arena.push_ready(crate::tree::ShortKind::Constant(literal.kind), literal.range);
    }
""" + marker)


def direct(src, expected):
    def build(match):
        group, variant, fields, continuation = match.groups()
        values = {}
        for field in fields.strip().rstrip(",").split(","):
            key, _, arg = field.strip().partition(": ")
            if key in values:
                raise ValueError(f"duplicate {key} in {variant}")
            values[key] = arg or key
        if variant == "Assign" and values.pop("type_comment") != "None":
            raise ValueError("assignment carries a type comment")
        keys = DIRECT[variant]
        if set(keys) != set(values):
            raise ValueError((variant, values))
        args = ", ".join(values[key] for key in keys)
        return (f"let kind = crate::tree::ShortKind::{group}{variant}({args});\n"
                f"{continuation}super::action::finish_ready(state, kind,")

    pattern = (r"let kind = NodeKind::(Expr|Stmt)\(\1::(" + "|".join(DIRECT)
               + r") \{([^{}]*)\}\);\n([^\n]*?)finish\(state, kind,")
    src, n = re.subn(pattern, build, src)
    if n != expected:
        raise ValueError(f"expected {expected} simple constructors, found {n}")
    return src


def displays(src, expected):
    src, n = re.subn(r"finish\(\s*state,\s*NodeKind::Expr\(Expr::(Tuple|List) \{ elts, ctx \}\),",
                     r"super::action::finish_ready(state, crate::tree::ShortKind::Expr\1(elts, ctx),", src)
    if n != expected:
        raise ValueError(f"expected {expected} display constructors, found {n}")
    return src


def attributes(src, expected):
    def build(match):
        ctx = match[1] or "ctx"
        return f"""    if crate::tree::fits(attr) {{
        let packed = crate::tree::ShortKind::Attribute(value.value, crate::tree::short_range(attr), {ctx});
        return super::action::finish_ready(state, packed, pos, value.end + 2);
    }}
""" + match[0]
    pattern = (r"    let kind = NodeKind::Expr\(Expr::Attribute \{\s*value: value\.value,\s*attr,\s*"
               r"ctx(?:: (ExprContext::Load))?,\s*\}\);\s*finish\(state, kind, pos, value.end \+ 2\)")
    src, n = re.subn(pattern, build, src)
    if n != expected:
        raise ValueError(f"expected {expected} attributes, found {n}")
    return src


def ready_compound(text):
    # The solid variant uses the final non-layout token as the range end.
    for name in ("If", "While"):
        old = """    let kind = NodeKind::Stmt(Stmt::@NAME@ {
        test: head.test,
        body,
        orelse,
    });
    finish_solid(state, kind, pos, end)"""
        new = """    let kind = crate::tree::ShortKind::Stmt@NAME@(head.test, body, orelse);
    let range = TextRange {
        start: super::start_offset(state, pos),
        end: super::last_solid_end(state, end, pos),
    };
    let node = state.arena.push_ready(kind, range)?;
    matched(node, end)"""
        text = replace_once(text, old.replace("@NAME@", name), new.replace("@NAME@", name))
    return text


def direct_writes(package):
    # The only side effect skipped by finish_ready is the pattern flag.
    # None of these constructors can produce a pattern.
    folder = package / "src/parser"
    tree = (package / "src/tree.rt").read_text()
    for name, fields in DIRECT.items():
        group = "Stmt" if name in STATEMENTS else "Expr"
        if f"=> ShortKind::{group}{name}({', '.join(fields)})," not in tree:
            raise ValueError(f"review direct writes after changing {name} field order")
    action = folder / "action.rt"
    text = action.read_text()
    if "matches!(kind, NodeKind::Pattern(_)) || old" not in text:
        raise ValueError("review direct node writes after changing track_pattern")
    action.write_text(leaves(text) + READY)
    for name, calls, lists, attrs in (("expression.rt", 8, 6, 1), ("target.rt", 4, 5, 2)):
        path = folder / name
        text = direct(path.read_text(), calls)
        path.write_text(attributes(displays(text, lists), attrs))
    stmt = folder / "statement.rt"
    compound = folder / "compound.rt"
    compound.write_text(ready_compound(compound.read_text()))
    stmt.write_text(direct(stmt.read_text(), 11))
    edit(stmt,
         ("finish(\n        state,\n        NodeKind::Stmt(Stmt::Expr { value: value.value }),",
          "super::action::finish_ready(\n        state,\n        crate::tree::ShortKind::StmtExpr(value.value),", 2),
         ("finish(state, NodeKind::Stmt(Stmt::Return { value }), pos, end)",
          "super::action::finish_ready(state, crate::tree::ShortKind::StmtReturn(value), pos, end)"))
    marker = "    let kind = NodeKind::Keyword(Keyword {\n        arg: Some(arg),"
    edit(folder / "argument.rt", (marker, """    if crate::tree::fits(arg) {
        let packed = crate::tree::ShortKind::Keyword(crate::tree::short_range(arg), value.value);
        return super::action::finish_ready(state, packed, pos, value.end);
    }
""" + marker))
