import re

from layout_model import FLAGS, groups, require, rust, snake


def token_expr(selector, value):
    if selector == "attribute":
        return f"Some(if *{value} {{ TokenKind::KwAssert }} else {{ TokenKind::KwWith }})"
    if selector == "heritage":
        return f"Some(if *{value} {{ TokenKind::KwExtends }} else {{ TokenKind::KwImplements }})"
    if selector == "prefix":
        return f"""Some(match {value} {{
                TypeOperator::Keyof => TokenKind::KwKeyof,
                TypeOperator::Unique => TokenKind::KwUnique,
                TypeOperator::Readonly => TokenKind::KwReadonly,
            }})"""
    if selector == "phase":
        return f"""match {value} {{
                ImportPhase::Ordinary => None,
                ImportPhase::TypeOnly => Some(TokenKind::KwType),
                ImportPhase::Deferred => Some(TokenKind::KwDefer),
            }}"""
    require(not selector, f"Unsupported token {selector}")
    return f"Some(*{value})"


def cell(c):
    value = c.field.var if c.field else None
    if c.form in {"child", "optional"}:
        entry = "None"
        if value is not None:
            entry = (f"Some(Handle::Arena(*{value}))" if c.field.ty == "NodeId"
                     else f"handle(*{value})")
        return f"Some(one({c.code}, {entry}))"
    if c.form in {"many", "optionalMany"}:
        entry = "None"
        if value is not None:
            if c.field.ty == "Option<Items>":
                return f"Some(optional_many({c.code}, {value}))"
            entry = f"Some({value})"
        return f"Some(many({c.code}, {entry}))"
    if c.form == "derived":
        item = "Derived"
    elif c.form == "flag":
        b = f"*{value}" if value else "false"
        if c.selector == "typed":
            b = f"matches!({value}, ImportPhase::TypeOnly)"
        item = f"Flag({b})"
    else:
        item = f"Token({token_expr(c.selector, value)})"
    return f"Some(Field {{ role: Role({c.code}), value: Value::{item} }})"


def read_case(row):
    bound = {c.field.name for c in row.columns if c.field}
    head = row.pattern(bound)
    arms = "\n".join(f"            {i} => {cell(c)}," for i, c in enumerate(row.columns))
    return f"""        {head} => match slot {{
{arms}
            _ => None,
        }},"""


def header_case(row):
    used = {"0"} if row.dynamic else set(FLAGS.get(row.raw, {}))
    head = row.pattern(used)
    if row.dynamic:
        return f"""        {head} => {{
            let Some(tag) = select_{snake(row.raw)}(*p0) else {{ return None }};
            Some(Header {{ tag, span: n.span, flags: context(n.context) }})
        }},"""
    tag = f"Tag::{row.target}"
    flags = "context(n.context)"
    if row.raw == "VariableDeclarationList":
        flags = "Flags { declaration: Some(*p0), missing: *p2, ..context(n.context) }"
    elif row.raw == "ModuleDeclaration":
        flags = "Flags { namespace_keyword: *p2, nested: *p3, global: *p4, ..context(n.context) }"
    return f"        {head} => Some(Header {{ tag: {tag}, span: n.span, flags: {flags} }}),"


def scalar_table(row):
    steps = []
    for option in row.choices:
        token = rust(option["token"])
        tag = option["tag"]
        steps.append(f"        TokenKind::{token} => Some(Tag::{tag}),")
    return f"""#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "Only the tokens in this Lean selector have tags")]
fn select_{snake(row.raw)}(key: TokenKind) -> Option<Tag> {{
    match key {{
{chr(10).join(steps)}
        _ => None,
    }}
}}"""


def arm(parts, result):
    line = "        " + parts[0]
    lines = []
    for part in parts[1:]:
        if len(line) + len(part) > 102:
            lines.append(line)
            line = "        | " + part
        else:
            line += " | " + part
    lines.append(line + " => " + result + ",")
    return "\n".join(lines)


def dispatch(rows, by_slot):
    name = "direct" if by_slot else "ordinary"
    ty = "Option<Field<'_>>" if by_slot else "Option<Header>"
    params = "n: &Node, slot: usize" if by_slot else "n: &Node"
    args = "n, slot" if by_slot else "n"
    body = read_case if by_slot else header_case
    funcs, arms, absent = [], [], []
    for index, batch in groups(rows):
        helper = f"{name}_{index}"
        live = []
        for row in batch:
            if row.manual or (by_slot and not row.columns):
                absent.append(row.rust_shape)
            else:
                live.append(row)
        if live:
            cases = "\n".join(body(row) for row in live)
            question = ('#[expect(clippy::question_mark, reason = "Aeneas does not model ? on Option")]\n'
                        if not by_slot and any(row.dynamic for row in live) else '')
            funcs.append(f"""#[rustfmt::skip]
#[expect(clippy::wildcard_enum_match_arm, reason = "The dispatcher selects this group of node layouts")]
{question}fn {helper}({params}) -> {ty} {{
    match &n.kind {{
{cases}
        _ => None,
    }}
}}""")
            arms.append(arm([r.rust_shape for r in live], f"{helper}({args})"))
    if absent:
        arms.append(arm(absent, "None"))
    funcs.append(f"""#[rustfmt::skip]
pub(super) fn {name}({params}) -> {ty} {{
    match &n.kind {{
{chr(10).join(arms)}
    }}
}}""")
    return "\n\n".join(funcs)


def render(rows):
    prologue = """use super::super::{ImportPhase, TypeOperator};
use super::{
    Field, Flags, Handle, Header, Items, Kind, Node, Role, Tag, TokenKind, Value, context, handle,
    many, one,
};

#[expect(clippy::ref_option, reason = "Aeneas does not model Option::as_ref")]
fn optional_many(role: usize, items: &Option<Items>) -> Field<'_> {
    match items {
        None => many(role, None),
        Some(xs) => many(role, Some(xs)),
    }
}"""
    sections = [prologue] + [scalar_table(r) for r in rows if r.dynamic]
    sections += [dispatch(rows, False), dispatch(rows, True)]
    return "\n\n".join(sections) + "\n"


def tags(layouts):
    return "pub enum Tag {\n" + "".join(f"    {name},\n" for name in layouts) + "}"


def install_tags(source, layouts):
    pattern = r"^pub enum Tag \{(?:\n(?:    [A-Za-z][A-Za-z0-9_]*,\n)*)?\}$"
    require(source.count("pub enum Tag {") == 1, "Expected a unique Tag enum")
    updated, count = re.subn(pattern, tags(layouts), source, flags=re.MULTILINE)
    require(count == 1, "Expected a simple Tag enum with one generated variant per line")
    return updated
