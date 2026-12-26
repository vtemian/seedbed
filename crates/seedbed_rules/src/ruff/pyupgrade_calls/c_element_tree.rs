use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::{Ast, NodeType};

use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const DEPRECATED_C_ELEMENT_TREE: Rule = Rule {
    name: "deprecated-c-element-tree",
    summary: "an import of xml.etree.cElementTree",
    advice: "import xml.etree.ElementTree",
    origin: Origin::Ruff("UP023"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for node in file.ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom]) {
        check_import(file, node, found);
    }
}

fn check_import(file: &FileContext<'_>, node: NodeId, found: &mut Diagnostics) {
    let ast = file.ast;
    let message = "`cElementTree` is deprecated, use `ElementTree`";
    let NodeKind::Stmt(Stmt::ImportFrom { module, level, .. }) = ast.kind(node) else {
        for alias in renamed(ast, node, "xml.etree.cElementTree") {
            found.push(file, alias, message.to_owned());
        }
        return;
    };
    let Some(module) = module.filter(|_| level.unwrap_or_default() == 0) else {
        return;
    };
    let module = ast.identifier(module);
    if module == "xml.etree.cElementTree" {
        found.push(file, node, message.to_owned());
    } else if module == "xml.etree" {
        for alias in renamed(ast, node, "cElementTree") {
            found.push(file, alias, message.to_owned());
        }
    }
}

fn renamed<'ast>(
    ast: &'ast Ast,
    import: NodeId,
    name: &'ast str,
) -> impl Iterator<Item = NodeId> + 'ast {
    ast.children(import).filter(move |alias| {
        matches!(
            ast.kind(*alias),
            NodeKind::Alias(alias) if alias.asname.is_some() && ast.identifier(alias.name) == name
        )
    })
}
