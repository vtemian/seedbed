"""Read nodes by value in the generated package, including its test drivers."""

import re
from pathlib import Path

from link_rattle import replace_once

HERE = Path(__file__).resolve().parent


def edit(path, *changes):
    text = path.read_text()
    for old, new, *count in changes:
        expected = count[0] if count else 1
        if text.count(old) != expected:
            raise ValueError(f"{path}: expected {expected} occurrences of {old!r}")
        text = text.replace(old, new)
    path.write_text(text)


def grammar_tests(tests):
    # The rule helpers borrow decoded fields for the lifetime of the result.
    # Only redirect their imports and entry points, leaving assertions intact.
    lib = tests / "lib.rt"
    lib.write_text(lib.read_text() + "mod decoded;\n")
    for path in tests.glob("*.rt"):
        if path == lib:
            continue
        text = path.read_text()
        names = [name for name in ("Tree", "RuleMatch") if f" {name}," in text]
        for name in names:
            text = replace_once(text, f" {name},", "")
        prefix = "use seedbed_python::{"
        text = replace_once(text, prefix, "use crate::decoded::{" + ", ".join(names) + "};\n    " + prefix)
        path.write_text(text)
        edit(path, ("seedbed_python::parse_rule(", "crate::decoded::parse_rule(",
                    2 if path.name == "dispatch.rt" else 1))
    call = "parse(source.as_bytes(), &tokens).ok()"
    edit(tests / "match_rules.rt", (call, call + ".map(crate::decoded::decode)"))
    (tests / "decoded.rt").write_bytes((HERE / "decoded.rt").read_bytes())


def by_value(package):
    src = package / "src"
    tree = src / "tree.rt"
    text = tree.read_text()
    body = text[text.index("pub enum Mod {"):text.index("pub struct Tree {")]
    derived = re.sub(r"^pub (?:struct|enum) ", r"#[derive(Clone, Copy)]\n\g<0>", body, flags=re.M)
    # Differential tests compare decoded nodes, including fields in wide rows.
    schema = text[:text.index("pub struct Tree {")]
    comparable = replace_once(schema, body, derived).replace(
        "#[derive(Clone, Copy)]", "#[derive(Clone, Copy, PartialEq)]")
    edit(tree, (schema, comparable),
         ("use crate::text::TextRange;", "use crate::text::TextRange;\nuse crate::PartialEq;"))
    edit(src / "text.rt",
         ("#[derive(Clone, Copy)]", "use crate::PartialEq;\n\n#[derive(Clone, Copy, PartialEq)]"))
    parser = src / "parser.rt"
    edit(parser, ("#[derive(Clone, Copy)]\nenum Memo {", "#[derive(Clone, Copy, PartialEq)]\nenum Memo {"))
    parser.write_text(parser.read_text() + "\n" + (HERE / "probe_tests.rt").read_text())
    edit(src / "parser/action.rt",
         ("let range = state.arena.nodes[index].range;\n    let kind = &state.arena.nodes[index].kind;",
          "let node = state.arena.node(index);\n    let range = node.range;\n    let kind = &node.kind;"),
         ("&state.arena.nodes[index].kind", "&state.arena.node(index).kind"),
         ("state.arena.nodes[index].range", "state.arena.node_range(index)", 2))
    edit(src / "check.rt",
         ("-> Option<&NodeKind>", "-> Option<NodeKind>", 2),
         ("Some(&arena.nodes[index].kind)", "Some(arena.node(index).kind)"),
         ("arena.nodes[index].range", "arena.node_range(index)", 2),
         ("=> Some(*body),", "=> Some(body),"),
         ("=> stmt_view_of(stmt),", "=> stmt_view_of(&stmt),"),
         ("=> expr_view_of(expr, start_at", "=> expr_view_of(&expr, start_at"),
         ("=> visit_kind(source, arena, marks, kind),", "=> visit_kind(source, arena, marks, &kind),"))
    edit(package / "examples/tree/main.rt",
         ("self.tree.nodes.get(index)", "self.tree.get(index)", 2),
         ("self.misplaced(node,", "self.misplaced(&node,"))
    edit(src / "parser.rt",
         ("parsed.nodes.iter().find_map(|node| {",
          "(0..parsed.nodes.len()).find_map(|i| {\n            let node = parsed.node(i);"),
         ("&parsed.nodes[usize::try_from(id.0).unwrap()]", "parsed.node(usize::try_from(id.0).unwrap())"),
         *((f"state.arena.nodes[{i}]", f"state.arena.node({i})") for i in range(3)),
         ("state.arena.nodes[index].range", "state.arena.node_range(index)", 2),
         ("tree.nodes[root]", "tree.node(root)", 3))
    grammar_tests(package / "tests")
