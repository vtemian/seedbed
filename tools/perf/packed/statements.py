"""Route packed statements from the first token, preserving low-budget probes."""

import re

from link_rattle import replace_once
from packed.access import edit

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


def dispatch_keywords(text):
    start = text.index("    let found = keyword_statement(source, state, pos, budget, KeywordStatement::Return)?;")
    end = text.index("\n}\n\nfn type_alias_statement(", start)
    old = text[start:end]
    names = re.findall(r"keyword_statement\(source, state, pos, budget, KeywordStatement::(\w+)\)", old)
    # Each alternative has a disjoint first token. Import also accepts 'from'.
    guards = text[text.index("fn starts_keyword_statement("):text.index("fn keyword_statement(")]
    if not names or re.findall(r"KeywordStatement::(\w+) =>", guards) != names:
        raise ValueError("review packed keyword statement alternatives")
    arms = []
    kinds = []
    for name in names:
        tokens = [f"TokenKind::Kw{name}"]
        if name == "Import":
            tokens.append("TokenKind::KwFrom")
        kinds.extend(tokens)
        arms.append(f"        {' | '.join(tokens)} => KeywordStatement::{name},")
    if re.findall(r"TokenKind::\w+", guards) != kinds or len(set(kinds)) != len(kinds):
        raise ValueError("review packed keyword statement guards")
    return replace_once(text, old, """    if pos >= state.tokens.len() {
        return no_match();
    }
    let which = match state.tokens[pos].kind {
""" + "\n".join(arms) + """
        _ => return no_match(),
    };
    keyword_statement(source, state, pos, budget, which)""")


def pack_statements(package):
    parser = package / "src/parser.rt"
    path = package / "src/parser/statement.rt"
    text = dispatch_keywords(path.read_text())
    guards = text[text.index("fn compound_function_def("):text.index("pub(super) fn parse_type_alias(")]
    compound = set(re.findall(r"TokenKind::\w+", SIMPLE)) - {"TokenKind::Name"}
    if set(re.findall(r"TokenKind::\w+", guards)) != compound:
        raise ValueError("review packed compound statement guards")
    first = "    let found = parse_compound_stmt(source, state, pos, budget)?;"
    targets = "    let targets = repeat_assigned_target(source, state, budget, empty)?;"
    text = replace_once(text, first, SIMPLE + first)
    path.write_text(replace_once(text, targets, ASSIGN + targets))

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
