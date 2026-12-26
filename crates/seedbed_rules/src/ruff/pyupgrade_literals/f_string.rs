use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap};

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::brace_format::{self, Accessor, Argument, Field, Part};
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, identifiers, seen_name, side_effects, string_parts};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const F_STRING: Rule = Rule {
    name: "f-string",
    summary: "a format call that an f-string can replace",
    advice: "use an f-string",
    origin: Origin::Ruff("UP032"),
    exempt_roles: &[],
    check: Check::File(check),
};

struct Values<'ast> {
    ast: &'ast Ast,
    positional: &'ast [NodeId],
    keywords: HashMap<Cow<'ast, str>, NodeId>,
    automatic: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Reference<'text> {
    Index(usize),
    Keyword(&'text str),
}

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if is_convertible(site) && !is_translated(file, site) {
            let message = "use an f-string instead of a format call".to_owned();
            found.push_range(&file.place, site.range(site.node), message);
        }
    }
}

fn is_convertible(site: Site<'_>) -> bool {
    let ast = site.ast;
    let Some(call) = call_arguments::call(ast, site.node) else {
        return false;
    };
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(call.func) else {
        return false;
    };
    if ast.identifier(*attr) != "format" {
        return false;
    }
    let Some(text) = constant_values::text(ast, *value) else {
        return false;
    };
    let mixes =
        |summary: &brace_format::Summary<'_>| summary.automatic > 0 && !summary.indices.is_empty();
    if !brace_format::summary(&text).is_ok_and(|summary| !summary.nested && !mixes(&summary)) {
        return false;
    }
    let Some(mut values) = values(ast, call) else {
        return false;
    };
    string_parts::of(ast, *value).all(|part| {
        string_parts::split(ast.text(part)).is_some_and(|literal| converts(&mut values, literal))
    })
}

fn values<'ast>(ast: &'ast Ast, call: Call<'ast>) -> Option<Values<'ast>> {
    let is_plain = |node: NodeId| !ast.text(ast.range(node)).contains(['\'', '"', '\n', '\r']);
    let starred = |node: &NodeId| matches!(ast.kind(*node), NodeKind::Expr(Expr::Starred { .. }));
    if call
        .args
        .iter()
        .any(|argument| starred(argument) || !is_plain(*argument))
    {
        return None;
    }
    let mut keywords = HashMap::new();
    for keyword in call.keywords {
        let (arg, value) = call_arguments::keyword_parts(ast, *keyword)?;
        if !is_plain(value) {
            return None;
        }
        keywords.insert(ast.identifier(arg?), value);
    }
    if call.args.is_empty() && keywords.is_empty() {
        return None;
    }
    Some(Values {
        ast,
        positional: call.args,
        keywords,
        automatic: 0,
    })
}

fn converts(values: &mut Values<'_>, literal: string_parts::Literal<'_>) -> bool {
    let content = if literal.is_raw() {
        Cow::Owned(literal.content.replace("\\N{", "\\M{"))
    } else {
        Cow::Borrowed(literal.content)
    };
    let Ok(parts) = brace_format::parse(&content) else {
        return false;
    };
    let mut seen = BTreeSet::new();
    parts.iter().all(|part| match part {
        Part::Literal(_) => true,
        Part::Field(field) => converts_field(values, &mut seen, field, literal.quote),
    })
}

fn converts_field<'text>(
    values: &mut Values<'_>,
    seen: &mut BTreeSet<Reference<'text>>,
    field: &Field<'text>,
    quote: &str,
) -> bool {
    let Ok(name) = brace_format::field_name(field.name) else {
        return false;
    };
    let reference = match name.argument {
        Argument::Automatic => {
            values.automatic += 1;
            Reference::Index(values.automatic - 1)
        }
        Argument::Index(index) => Reference::Index(index),
        Argument::Keyword(keyword) => Reference::Keyword(keyword),
    };
    let argument = match reference {
        Reference::Index(index) => values.positional.get(index),
        Reference::Keyword(keyword) => values.keywords.get(keyword),
    };
    let Some(argument) = argument.copied() else {
        return false;
    };
    if !seen.insert(reference) && side_effects::contains_effect_in(values.ast, &|_| false, argument)
    {
        return false;
    }
    let inner_quote = if quote == "\"" { '\'' } else { '"' };
    let fits = |accessor: &Accessor<'_>| match accessor {
        Accessor::Attribute(attribute) => identifiers::is_identifier(attribute),
        Accessor::Index(_) => true,
        Accessor::Key(key) => !key.contains([inner_quote, '\\']),
    };
    name.accessors.iter().all(fits)
        && field
            .conversion
            .is_none_or(|conversion| matches!(conversion, 's' | 'r' | 'a'))
}

fn is_translated<'file>(file: &FileContext<'file>, site: Site<'file>) -> bool {
    let mut current = Some(site.node);
    while let Some(node) = current {
        if let Some(call) = call_arguments::call(site.ast, node)
            && seen_name::qualified_name(file, site.place(call.func)).is_some_and(|name| {
                name.is("django.utils.translation.gettext")
                    || name.is("django.utils.translation.gettext_lazy")
            })
        {
            return true;
        }
        current = site.ast.parent(node);
    }
    false
}
