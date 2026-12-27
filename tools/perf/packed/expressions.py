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
    text = pack_calls(parser, text)
    path.write_text(text + "\n" + (HERE / "expression_tests.rt").read_text())
    examples = '            "f(x).items[0]",'
    edit(parser.parent / "parser.rt", (examples, examples + """
            "f(x for x in xs).a.b[0].c.d()",
            "x.a.b()[0].c.d ** -y + 3",
            "a | b ^ c & d << e + f * -g ** h","""))


def pack_calls(parser, text):
    path = parser / "argument.rt"
    args = path.read_text()
    args = replace_once(args, """    let sequence = repeat_separated(
        source,
        state,
        budget,
        Separated::CommaArgument,
        first_item(first.value, first.end),
    )?;
""", """    positional_tail(source, state, budget, first_item(first.value, first.end), true)
}

pub(super) fn positional_tail(
    source: &[u8], state: &mut Parser, budget: usize, mut sequence: super::Sequence, more: bool,
) -> Step<(Vec<NodeId>, Vec<NodeId>)> {
    while more && at(state, sequence.end, TokenKind::Comma) {
        let Some(next) = argument_item(source, state, sequence.end + 1, budget)? else {
            break;
        };
        if next.end <= sequence.end {
            break;
        }
        sequence.items.push(next.value);
        sequence.end = next.end;
    }
""")
    args = replace_once(args, "Parser, Separated, Step", "Parser, Step")
    args = replace_once(args, "no_match, repeat_separated,", "no_match,")
    # At zero budget even a prefix mismatch can be a depth error.
    for rule, condition in (
        ("parse_starred_expression", "at(state, pos, TokenKind::Star)"),
        ("parse_assignment_expression", "(at(state, pos, TokenKind::Name) && at(state, pos + 1, TokenKind::ColonEqual))"),
    ):
        old = f"""    let found = {rule}(source, state, pos, budget)?;
    if let Some(hit) = found {{
        return Ok(Some(hit));
    }}"""
        new = f"""    if budget == 0 || {condition} {{
        if let Some(hit) = {rule}(source, state, pos, budget)? {{
            return Ok(Some(hit));
        }}
    }}"""
        args = replace_once(args, old, new)
    path.write_text(args)
    start = text.index("fn call_with_generator(")
    end = text.index("\n}", start) + 2
    old = text[start:end]
    if old.count("parse_genexp(source, state, func.end, budget)?") != 1:
        raise ValueError("review packed generator argument probe")
    return replace_once(text, old, (HERE / "calls.rt").read_text().rstrip())
