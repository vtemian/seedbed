use seedbed_python::{ExceptHandler, Expr, ExprContext, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::ruff::target_version;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const AMBIGUOUS_VARIABLE_NAME: Rule = Rule {
    name: "ambiguous-variable-name",
    summary: "a variable named l, I or O",
    advice: "use a longer name",
    origin: Origin::Ruff("E741"),
    exempt_roles: &[],
    check: Check::File(variables),
};

pub(super) const AMBIGUOUS_CLASS_NAME: Rule = Rule {
    name: "ambiguous-class-name",
    summary: "a class named l, I or O",
    advice: "use a longer name",
    origin: Origin::Ruff("E742"),
    exempt_roles: &[],
    check: Check::File(classes),
};

pub(super) const AMBIGUOUS_FUNCTION_NAME: Rule = Rule {
    name: "ambiguous-function-name",
    summary: "a function named l, I or O",
    advice: "use a longer name",
    origin: Origin::Ruff("E743"),
    exempt_roles: &[],
    check: Check::File(functions),
};

const VARIABLES: [NodeType; 5] = [
    NodeType::Name,
    NodeType::Arg,
    NodeType::Global,
    NodeType::Nonlocal,
    NodeType::ExceptHandler,
];

fn variables(file: &FileContext<'_>, found: &mut Diagnostics) {
    if target_version::is_stub(file) {
        return;
    }
    for node in file.ast.of_kinds(&VARIABLES) {
        for range in bound_names(file.ast, node) {
            report(file, range, "variable", found);
        }
    }
}

fn classes(file: &FileContext<'_>, found: &mut Diagnostics) {
    for class in file.ast.of_kind(NodeType::ClassDef) {
        if let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = file.ast.kind(class) {
            report(file, *name, "class", found);
        }
    }
}

fn functions(file: &FileContext<'_>, found: &mut Diagnostics) {
    for function in file.ast.functions() {
        if let NodeKind::Stmt(
            Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. },
        ) = file.ast.kind(function)
        {
            report(file, *name, "function", found);
        }
    }
}

fn bound_names(ast: &Ast, node: NodeId) -> Vec<TextRange> {
    match ast.kind(node) {
        NodeKind::Expr(Expr::Name {
            id,
            ctx: ExprContext::Store,
        }) => vec![*id],
        NodeKind::Arg(arg) => vec![arg.arg],
        NodeKind::Stmt(Stmt::Global { names } | Stmt::Nonlocal { names }) => {
            let start = usize::try_from(names.start).unwrap_or_default();
            let len = usize::try_from(names.len).unwrap_or_default();
            let identifiers = ast.tree().identifiers.get(start..start + len);
            identifiers.unwrap_or_default().to_vec()
        }
        NodeKind::ExceptHandler(ExceptHandler::ExceptHandler { name, .. }) => {
            name.iter().copied().collect()
        }
        NodeKind::Mod(_)
        | NodeKind::Stmt(_)
        | NodeKind::Expr(_)
        | NodeKind::Comprehension(_)
        | NodeKind::Arguments(_)
        | NodeKind::Keyword(_)
        | NodeKind::Alias(_)
        | NodeKind::WithItem(_)
        | NodeKind::MatchCase(_)
        | NodeKind::Pattern(_)
        | NodeKind::TypeIgnore(_)
        | NodeKind::TypeParam(_) => Vec::new(),
    }
}

fn report(file: &FileContext<'_>, range: TextRange, kind: &str, found: &mut Diagnostics) {
    let name = file.ast.identifier(range);
    let mut characters = name.chars();
    let (Some(only), None) = (characters.next(), characters.next()) else {
        return;
    };
    if let Some(folded) = ambiguous(only) {
        let message = format!("ambiguous {kind} name: `{folded}`");
        found.push_range(&file.place, range, message);
    }
}

fn ambiguous(character: char) -> Option<char> {
    if is_small_l(character) {
        Some('l')
    } else if is_capital_i(character) {
        Some('I')
    } else if is_capital_o(character) {
        Some('O')
    } else {
        None
    }
}

fn is_small_l(character: char) -> bool {
    matches!(
        character,
        'l' | '\u{2e1}'
            | '\u{2097}'
            | '\u{2113}'
            | '\u{217c}'
            | '\u{ff4c}'
            | '\u{1d425}'
            | '\u{1d459}'
            | '\u{1d48d}'
            | '\u{1d4c1}'
            | '\u{1d4f5}'
            | '\u{1d529}'
            | '\u{1d55d}'
            | '\u{1d591}'
            | '\u{1d5c5}'
            | '\u{1d5f9}'
            | '\u{1d62d}'
            | '\u{1d661}'
            | '\u{1d695}'
    )
}

fn is_capital_i(character: char) -> bool {
    matches!(
        character,
        'I' | '\u{1d35}'
            | '\u{2110}'
            | '\u{2111}'
            | '\u{2160}'
            | '\u{ff29}'
            | '\u{1d408}'
            | '\u{1d43c}'
            | '\u{1d470}'
            | '\u{1d4d8}'
            | '\u{1d540}'
            | '\u{1d574}'
            | '\u{1d5a8}'
            | '\u{1d5dc}'
            | '\u{1d610}'
            | '\u{1d644}'
            | '\u{1d678}'
    )
}

fn is_capital_o(character: char) -> bool {
    matches!(
        character,
        'O' | '\u{1d3c}'
            | '\u{ff2f}'
            | '\u{1d40e}'
            | '\u{1d442}'
            | '\u{1d476}'
            | '\u{1d4aa}'
            | '\u{1d4de}'
            | '\u{1d512}'
            | '\u{1d546}'
            | '\u{1d57a}'
            | '\u{1d5ae}'
            | '\u{1d5e2}'
            | '\u{1d616}'
            | '\u{1d64a}'
            | '\u{1d67e}'
    )
}
