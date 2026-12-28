"""Specialize the packed parser's operator and primary dispatch."""

import re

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
    pack_slice(parser / "display.rt")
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
    path.write_text(pack_keyword_gather(args))
    start = text.index("fn call_with_generator(")
    end = text.index("\n}", start) + 2
    old = text[start:end]
    if old.count("parse_genexp(source, state, func.end, budget)?") != 1:
        raise ValueError("review packed generator argument probe")
    return replace_once(text, old, (HERE / "calls.rt").read_text().rstrip())


def pack_slice(path):
    text = path.read_text()
    start = text.index("pub(super) fn parse_slice(")
    stop = text.index("fn optional_expression(", start)
    old = text[start:stop]
    if old.count("parse_named_expression(source, state, pos, budget)") != 1:
        raise ValueError("review packed slice fallback")
    # Keep the original fallback in the tests. The only caller of slice_range
    # accepts a named expression when the lower bound has no following colon.
    if text.count("slice_range(") != 2:
        raise ValueError("review packed slice callers")
    lo = text.index("fn slice_range(")
    hi = text.index("fn slice_step(", lo)
    original = old.replace("pub(super) fn parse_slice(", "fn original_slice(")
    original += "#[cfg(test)]\n" + text[lo:hi]
    original = original.replace("slice_range(", "original_slice_range(")
    check = "    if !at(state, after_lower, TokenKind::Colon) {"
    text = replace_once(text, check, """    // With two descents available the assignment probe misses, and
    // parse_expression would return the same memo entry. Retain both
    // walrus checks and the original budget errors near the depth limit.
    if budget > 1 && !at(state, after_lower, TokenKind::Colon)
        && !at(state, after_lower, TokenKind::ColonEqual)
        && !at(state, pos + 1, TokenKind::ColonEqual)
    {
        if let Some(value) = lower {
            return matched(value, after_lower);
        }
    }
""" + check)
    path.write_text(text + "\n#[cfg(test)]\n" + original + (HERE / "slice_tests.rt").read_text())


def pack_keyword_gather(text):
    start = text.index("fn keyword_gather(")
    end = text.index("pub(super) fn parse_starred_expression(", start)
    old = text[start:end]
    helpers = re.findall(r"^fn (\w+)\(", old, re.M)
    if helpers != ["keyword_gather", "repeat_keywords", "comma_keyword_item", "add_keyword_item", "keyword_item"]:
        raise ValueError("review packed keyword gathering")
    original = old.replace("fn ", "#[cfg(test)]\nfn ").replace("ParseError", "crate::error::ParseError")
    original = re.sub(r"\b(keyword_gather|keyword_item)\(", r"original_\1(", original)
    begin = old.index("    let found = keyword_item(source, state, pos, budget, which)?;")
    dispatch = old[old.index("fn keyword_item("):]
    alternatives = "    match which {"
    dispatch = replace_once(dispatch, alternatives, """    // A name cannot start either starred fallback. OrStarred still
    // descends a second time on a miss, so leave small budgets alone.
    if budget > 1 && at(state, pos, TokenKind::Name) {
        return named_keyword(source, state, pos, budget - 1);
    }
""" + alternatives)
    # The cursor may probe past a comma. Only a successful item advances end.
    loop = """    let mut starred = Vec::new();
    let mut keywords = Vec::new();
    let mut cursor = pos;
    let mut end = pos;
    loop {
        let Some(hit) = keyword_item(source, state, cursor, budget, which)? else {
            break;
        };
        if hit.end <= end {
            break;
        }
        if at(state, cursor, TokenKind::Star) {
            starred.push(hit.value);
        } else {
            keywords.push(hit.value);
        }
        end = hit.end;
        if !at(state, end, TokenKind::Comma) {
            break;
        }
        cursor = end + 1;
    }
    if end == pos {
        return no_match();
    }
    matched(KeywordGather { starred, keywords, end }, end)
}

"""
    text = replace_once(text, old, old[:begin] + loop + dispatch)
    text = replace_once(text, "use crate::error::ParseError;\n", "")
    return text + "\n" + original + (HERE / "keyword_tests.rt").read_text()
