"""Specialize the packed definition, parameter and dotted import rules."""

from link_rattle import replace_once
from packed.access import HERE, edit


def definitions(path):
    text = path.read_text()
    for kind, start in (("function", "def + 2"), ("class", "pos + 2")):
        raw = f"return parse_{kind}_def_raw(source, state, pos, budget);"
        probe = """    let found = parse_decorators(source, state, pos, budget)?;
    let Some(decorators) = found else {
        """ + raw
        # Both parse_decorators and the raw rule first descend at pos.
        text = replace_once(text, probe, """    if !at(state, pos, TokenKind::At) {
        """ + raw + """
    }
""" + probe)
        params = f"parse_type_params(source, state, {start}, budget)?"
        text = replace_once(text, f"    let found = {params};", f"""    let found = if budget > 0 && !at(state, {start}, TokenKind::Lsqb) {{
        None
    }} else {{
        {params}
    }};""")
    path.write_text(text)


def parameters(parser):
    text = (parser / "parameter.rt").read_text()
    after = """    if budget <= 64 {
        return parameters_full(source, state, pos, budget);
    }
"""
    text = replace_once(text, after, after + """    if at(state, pos, TokenKind::Rpar) {
        return no_match();
    }
""")
    # Leave both descents in place when either could report TooDeep.
    for rule in ("param_then", "param_default_then", "param_maybe_default_then"):
        probe = f"""    let budget = descend(state, pos, budget)?;
    let found = {rule}(source, state, pos, budget, Follow::Comma)?;"""
        text = replace_once(text, probe, """    if budget > 1 && !at(state, pos, TokenKind::Name) {
        return no_match();
    }
""" + probe)
    annotation = "    let found = parse_annotation(source, state, pos + 1, budget)?;"
    (parser / "parameter.rt").write_text(replace_once(text, annotation, """    if budget > 0 && !at(state, pos + 1, TokenKind::Colon) {
        return add_annotated_arg(state, pos, None, pos + 1);
    }
""" + annotation))

    action = parser / "action.rt"
    text = action.read_text()
    for field, value, end in (("annotation", "annotation", "end"), ("annotation: None", "None", "pos + 1")):
        original = f"""    let kind = NodeKind::Arg(Arg {{
        arg: name,
        {field},
        type_comment: None,"""
        text = replace_once(text, original, f"""    if crate::tree::fits(name) {{
        let kind = crate::tree::ShortKind::Arg(crate::tree::short_range(name), {value});
        return finish_ready(state, kind, pos, {end});
    }}
""" + original)
    action.write_text(text)


def dotted_names(path):
    original = "    left_recursive(source, state, pos, budget, Memoized::DottedName)"
    edit(path,
         ("Alias, Expr, ExprContext,", "Alias, ExprContext,"),
         (original, """    if budget > 0 && pos < state.memo.rows.len() {
        let rule = Memoized::DottedName;
        match super::memo_get(state, pos, rule) {
            super::Memo::Unknown => {}
            existing => return super::memo_found(existing),
        }
        super::memo_put(state, pos, rule, super::Memo::NoMatch);
        let Some(mut found) = dotted_name_first(state, pos)? else {
            return no_match();
        };
        loop {
            let item = super::Memo::Matched { node: found.value, end: found.end };
            super::memo_put(state, pos, rule, item);
            if !at(state, found.end, TokenKind::Dot) || !at(state, found.end + 1, TokenKind::Name) {
                // Preserve the node allocated on the final unsuccessful growth attempt.
                let _ = dotted_name_first(state, pos)?;
                return Ok(Some(found));
            }
            let Some(next) = dotted_name_node(state, pos, found.end + 2)? else {
                return Ok(Some(found));
            };
            found = next;
        }
    }
""" + original),
         ("""    let id = node_range(state, pos, end);
    let kind = NodeKind::Expr(Expr::Name {
        id,
        ctx: ExprContext::Load,
    });
    finish(state, kind, pos, end)""", """    let kind = crate::tree::ShortKind::Name(ExprContext::Load);
    super::action::finish_ready(state, kind, pos, end)"""))
    path.write_text(path.read_text() + "\n" + (HERE / "declaration_tests.rt").read_text())


def pack_declarations(package):
    parser = package / "src/parser"
    definitions(parser / "definition.rt")
    parameters(parser)
    dotted_names(parser / "import.rt")
