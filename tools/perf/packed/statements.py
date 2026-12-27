"""Route packed statements from the first token, preserving low-budget probes."""

import re
from textwrap import indent

from link_rattle import replace_once
from packed.access import HERE, edit

SIMPLE = """    // A compound miss still descends into both compound_stmt and match_stmt.
    if budget > 1 && pos < state.tokens.len() {
        match state.tokens[pos].kind {
            TokenKind::KwDef | TokenKind::KwIf | TokenKind::KwClass | TokenKind::KwWith
                | TokenKind::KwFor | TokenKind::KwTry | TokenKind::KwWhile
                | TokenKind::KwAsync | TokenKind::At => {}
            TokenKind::Name => {
                if !at_soft_keyword(source, state, pos, b"match") {
                    return simple_batch(source, state, pos, budget);
                }
            }
            _ => return simple_batch(source, state, pos, budget),
        }
    }
"""

ASSIGN = """    // For a bare name followed by '=', use the same second-target
    // lookahead as repeat_assigned_target without allocating a temporary Vec.
    if budget > 600 && at(state, pos, TokenKind::Name)
        && at(state, pos + 1, TokenKind::Equal)
        && no_assignment_marker(state, pos + 2, budget, true)
    {
        let target = store_name(state, pos)?;
        let Some(value) = parse_annotated_rhs(source, state, pos + 2, budget)? else {
            return no_match();
        };
        if at(state, value.end, TokenKind::Equal) {
            return no_match();
        }
        let targets = add_list(state, &[target])?;
        let kind = crate::tree::ShortKind::StmtAssign(targets, value.value);
        return super::action::finish_ready(state, kind, pos, value.end);
    }
"""

ROUTE_NAME = """    // A type alias needs another Name. At this depth Name '='
    // also rules out annotation without probing a target or writing a node.
    if budget > 601 && at(state, pos, TokenKind::Name)
        && !at(state, pos + 1, TokenKind::Name)
    {
        if at(state, pos + 1, TokenKind::Equal) {
            if let Some(hit) = chained_assignment(source, state, pos, budget - 1)? {
                return Ok(Some(hit));
            }
            if let Some(hit) = augmented_assignment(source, state, pos, budget - 1)? {
                return Ok(Some(hit));
            }
        } else if !no_assignment_marker(state, pos, budget, false) {
            if let Some(hit) = assignment_full(source, state, pos, budget)? {
                return Ok(Some(hit));
            }
        }
        return expression_statement(source, state, pos, budget);
    }
"""


def dispatch_keywords(text):
    start = text.index("    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Return)?;")
    end = text.index("\n}\n\nfn type_alias_statement(", start)
    old = text[start:end]
    names = re.findall(r"keyword_statement\(source, state, pos, budget, KeywordStatement::(\w+)\)", old)
    # Each alternative has a disjoint first token. Import also accepts 'from'.
    guards = text[text.index("fn starts_keyword_statement("):text.index("fn keyword_statement(")]
    helpers = text[text.index("fn keyword_statement("):text.index("fn finish_keyword(")]
    calls = re.findall(r"KeywordStatement::(\w+) => (parse_\w+\(source, state, pos, budget\)),", helpers)
    if (not names or re.findall(r"KeywordStatement::(\w+) =>", guards) != names
            or [key for key, _ in calls] != names):
        raise ValueError("review packed keyword statement alternatives")
    arms = []
    kinds = []
    for name, call in calls:
        tokens = [f"TokenKind::Kw{name}"]
        if name == "Import":
            tokens.append("TokenKind::KwFrom")
        kinds.extend(tokens)
        arms.append(f"        {' | '.join(tokens)} => {call},")
    if re.findall(r"TokenKind::\w+", guards) != kinds or len(set(kinds)) != len(kinds):
        raise ValueError("review packed keyword statement guards")
    enum = text[text.index("#[derive(Clone, Copy)]\nenum KeywordStatement {"):text.index("pub(super) fn parse_file(")]
    text = replace_once(replace_once(text, enum, ""), guards + helpers, "")
    return replace_once(text, old, """    if pos >= state.tokens.len() {
        return no_match();
    }
    match state.tokens[pos].kind {
""" + "\n".join(arms) + """
        _ => no_match(),
    }""")


def dispatch_compound(text):
    start = text.index("    let found = compound_function_def(")
    end = text.index("    parse_match_stmt(", start)
    guards = text[text.index("fn compound_function_def("):text.index("pub(super) fn parse_type_alias(")]
    # Retain source order when decorators or async can start multiple rules.
    names = re.findall(r"let found = (compound_\w+)\(", text[start:end])
    choices = {}
    blocks = guards.split("fn ")[1:]
    if [block.split("(")[0] for block in blocks] != names:
        raise ValueError("review packed compound alternatives")
    for block in blocks:
        kinds = re.findall(r"!at\(state, pos, (TokenKind::\w+)\)", block)
        calls = re.findall(r"parse_\w+\(source, state, pos, budget\)", block)
        guard = " && ".join(f"!at(state, pos, {kind})" for kind in kinds)
        body = " ".join(block[block.index("{"):].split())
        if (not kinds or len(calls) != 1
                or body != f"{{ if {guard} {{ return no_match(); }} {calls[0]} }}"):
            raise ValueError("review packed compound guards")
        for kind in kinds:
            choices.setdefault(kind, []).append(calls[0])
    if set(choices) != set(re.findall(r"TokenKind::\w+", SIMPLE)) - {"TokenKind::Name"}:
        raise ValueError("review packed compound statement starters")
    arms = []
    for kind, calls in choices.items():
        if len(calls) == 1:
            arms.append(f"            {kind} => {calls[0]}?,")
            continue
        arms.append(f"            {kind} => {{")
        for call in calls[:-1]:
            arms.append(f"""                if let Some(hit) = {call}? {{
                    return Ok(Some(hit));
                }}""")
        arms.append(f"                {calls[-1]}?\n            }}")
    text = replace_once(text, guards, "")
    return replace_once(text, text[start:end], """    if pos < state.tokens.len() {
        let found = match state.tokens[pos].kind {
""" + "\n".join(arms) + """
            _ => None,
        };
        if let Some(hit) = found {
            return Ok(Some(hit));
        }
    }
""")


def assignment_scan(text):
    first = text.index("fn assignment_marker(")
    scan = text.index("fn no_assignment_marker(", first)
    start = text.index("{", scan) + 1
    end = text.index("\n}", start)
    markers = re.findall(r"TokenKind::\w+", text[first:scan])
    if (len(markers) != 16 or markers[:2] != ["TokenKind::Equal"] * 2
            or "i - pos > 32" not in text[start:end] or "budget <= 600" not in text[start:end]):
        raise ValueError("review packed assignment lookahead")

    # Stop at the first marker or newline, including offset 32.
    def loop(tokens):
        return """    while i < stop {
        match state.tokens[i].kind {
            TokenKind::Newline => return true,
            """ + " | ".join(tokens) + """ => return false,
            _ => {}
        }
        i += 1;
    }
"""

    text = replace_once(text, text[start:end], """
    if budget <= 600 || pos >= state.tokens.len() {
        return false;
    }
    let stop = if state.tokens.len() - pos > 33 { pos + 33 } else { state.tokens.len() };
    let mut i = pos;
    if chain {
""" + indent(loop(markers[:1]), "    ") + """        return false;
    }
""" + loop(markers[1:]) + "    false")
    text = replace_once(text, text[first:scan], "")
    return replace_once(text, "use crate::PartialEq;\n", "")


def pack_statements(package):
    parser = package / "src/parser.rt"
    path = package / "src/parser/statement.rt"
    text = assignment_scan(dispatch_compound(dispatch_keywords(path.read_text())))
    route = "    if super::cannot_start_expression(state, pos, budget) {"
    original = text[text.index("pub(super) fn simple_stmt_raw("):text.index("fn keyword_statements(")]
    slow = replace_once(original, "pub(super) fn simple_stmt_raw(", "fn original_simple_stmt(")
    text = replace_once(text, route, ROUTE_NAME + route)
    first = "    let found = parse_compound_stmt(source, state, pos, budget)?;"
    targets = "    let targets = repeat_assigned_target(source, state, budget, empty)?;"
    text = replace_once(text, first, SIMPLE + first)
    text = replace_once(text, targets, ASSIGN + targets)
    path.write_text(text + "\n#[cfg(test)]\n" + slow + (HERE / "statement_tests.rt").read_text())
    edit(package / "src/parser/compound.rt",
         ("node_range, seq_extend, singleton_seq", "node_range"),
         ("sequence.items = seq_extend(sequence.items, &singleton_seq(hit.value));",
          "sequence.items.push(hit.value);", 3),
         ("""        let orelse = singleton_seq(elif.value);
        return finish_if(state, pos, &head.value, &orelse, elif.end);""",
          "        return finish_if(state, pos, &head.value, &[elif.value], elif.end);"))

    test = "    fn colons_on_the_right_do_not_start_a_chained_target() {"
    edit(parser, (test, r"""    fn packed_statement_dispatch_keeps_soft_keywords_and_chained_targets() {
        for text in [
            "match = 1", "match x:\n case _: pass", "type = 1", "type X = int",
            "@deco\nasync def f(): pass", "from m import name", "if ok: pass",
        ] {
            let Ok(tokens) = tokenize(text.as_bytes()) else { panic!("lexer"); };
            assert!(parse(text.as_bytes(), &tokens).is_ok(), "{text}");
        }
        for (text, count) in [("match = x", 1u32), ("x = f(k=v)", 1), ("x = y = 1", 2)] {
            let source = text.as_bytes();
            let Ok(tokens) = tokenize(source) else { panic!("lexer"); };
            for budget in [600usize, 601, 602, MAX_DEPTH] {
                let Ok(mut state) = start_parser(&tokens) else { panic!("tokens"); };
                let Ok(Some(hit)) = super::statement::parse_assignment(source, &mut state, 0, budget)
                    else { panic!("assignment"); };
                assert_eq!(hit.end + 2, state.tokens.len());
                let NodeKind::Stmt(Stmt::Assign { targets, .. }) = state.arena.node(widen(hit.value.0)).kind
                    else { panic!("missing assignment"); };
                assert_eq!(targets.len, count);
            }
        }
    }

    #[test]
""" + test))
