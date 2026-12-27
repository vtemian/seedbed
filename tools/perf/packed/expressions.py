"""Specialize the packed parser's operator and primary dispatch."""

from link_rattle import replace_once
from packed.access import HERE, edit


def accept_base(text, name, arg):
    # The caller selects the suffix and passes the primary it just read.
    signature = f"fn {name}("
    prefix = f"""    let found = parse_primary(source, state, pos, budget)?;
    let Some({arg}) = found else {{
        return no_match();
    }};
"""
    args = "source: &[u8], state: &mut Parser, pos: usize, budget: usize"
    original = args
    if name == "call_with_generator":
        original = "\n    " + args.replace(", ", ",\n    ") + ",\n"
    header = f"{signature}{original}) -> Step<NodeId>"
    updated = f"{signature}{args}, {arg}: &super::Hit<NodeId>) -> Step<NodeId> {{\n"
    return replace_once(text, header + "\n{\n" + prefix, updated)


def pack_expressions(package):
    parser = package / "src/parser"
    path = parser / "expression.rt"
    text = path.read_text()
    first = "    let first = parse_bitwise_xor(source, state, pos, budget)?;"
    text = replace_once(text, first, (HERE / "binary.rt").read_text() + first)
    unary = "    let found = unary(source, state, pos, budget, Unary::Plus)?;"
    text = replace_once(text, unary, """    if budget > 0 && pos < state.tokens.len()
        && !matches!(state.tokens[pos].kind, TokenKind::Plus | TokenKind::Minus | TokenKind::Tilde)
    {
        return parse_power(source, state, pos, budget);
    }
""" + unary)

    start = text.index("    let found = attribute(source, state, pos, budget)?;")
    end = text.index("fn call_with_generator(", start)
    old = text[start:end]
    alternatives = "".join(f"""    let found = {name}(source, state, pos, budget)?;
    if let Some(hit) = found {{
        return Ok(Some(hit));
    }}
""" for name in ("attribute", "call_with_generator", "call", "subscript"))
    if not old.startswith(alternatives + "    parse_atom(source, state, pos, budget)\n}"):
        raise ValueError("review packed primary alternatives")
    if "crate::tree::ShortKind::Attribute(" not in old:
        raise ValueError("review packed attribute construction")
    text = replace_once(text, old, (HERE / "primary.rt").read_text() + "\n")
    for name, argument in (("call_with_generator", "func"), ("call", "func"), ("subscript", "value")):
        text = accept_base(text, name, argument)
    path.write_text(text + "\n" + (HERE / "expression_tests.rt").read_text())
    examples = '            "f(x).items[0]",'
    edit(parser.parent / "parser.rt", (examples, examples + """
            "f(x for x in xs).a.b[0].c.d()",
            "x.a.b()[0].c.d ** -y + 3",
            "a | b ^ c & d << e + f * -g ** h","""))
