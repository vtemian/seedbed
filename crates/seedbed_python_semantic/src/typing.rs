use std::collections::{HashMap, HashSet};
use std::ops::Range;

use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::Ast;

use crate::walk::{Context, Walker};

const MODULES: &[&str] = &["typing", "typing_extensions", "annotationlib"];

const FUNCTIONS: &[TypeTaker] = &[
    TypeTaker {
        name: "cast",
        positions: 0..1,
        keywords: &["typ"],
    },
    TypeTaker {
        name: "ForwardRef",
        positions: 0..1,
        keywords: &["arg"],
    },
    TypeTaker {
        name: "NewType",
        positions: 1..2,
        keywords: &["tp"],
    },
    TypeTaker {
        name: "TypeAliasType",
        positions: 1..2,
        keywords: &["value"],
    },
    TypeTaker {
        name: "TypeVar",
        positions: 1..usize::MAX,
        keywords: &["bound", "default"],
    },
    TypeTaker {
        name: "ParamSpec",
        positions: 0..0,
        keywords: &["bound", "default"],
    },
    TypeTaker {
        name: "TypeVarTuple",
        positions: 0..0,
        keywords: &["default"],
    },
];

pub(crate) struct TypeTaker {
    name: &'static str,
    positions: Range<usize>,
    keywords: &'static [&'static str],
}

#[derive(Default)]
pub(crate) struct TypingNames {
    functions: HashMap<String, &'static TypeTaker>,
    modules: HashSet<String>,
}

impl TypingNames {
    pub(crate) fn import(&mut self, path: &str, bound: &str) {
        if MODULES.contains(&path) {
            self.modules.insert(bound.to_owned());
        } else {
            self.modules.remove(bound);
        }
    }

    pub(crate) fn import_member(&mut self, module: Option<&str>, name: &str, bound: &str) {
        let from_typing = module.is_some_and(|module| MODULES.contains(&module));
        let function = FUNCTIONS.iter().find(|function| function.name == name);
        match function.filter(|_| from_typing) {
            Some(function) => {
                self.functions.insert(bound.to_owned(), function);
            }
            None => {
                self.functions.remove(bound);
            }
        }
    }

    pub(crate) fn import_star(&mut self, module: Option<&str>) {
        if module.is_some_and(|module| MODULES.contains(&module)) {
            let functions = FUNCTIONS.iter();
            self.functions
                .extend(functions.map(|function| (function.name.to_owned(), function)));
        }
    }

    fn called(&self, ast: &Ast, function: NodeId) -> Option<&'static TypeTaker> {
        if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(function) {
            return self.functions.get(ast.identifier(*id).as_ref()).copied();
        }
        let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = ast.kind(function) else {
            return None;
        };
        let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(*value) else {
            return None;
        };
        if !self.modules.contains(ast.identifier(*id).as_ref()) {
            return None;
        }
        let name = ast.identifier(*attr);
        FUNCTIONS.iter().find(|function| function.name == name)
    }
}

pub(crate) fn call(walker: &mut Walker<'_>, node: NodeId, function: NodeId, context: Context) {
    let context = context.names_types(false);
    let Some(taker) = walker.draft.typing.called(walker.ast, function) else {
        walker.children(node, context);
        return;
    };
    let ast = walker.ast;
    let mut counted = true;
    for (at, child) in ast.children(node).enumerate() {
        counted = counted && !matches!(ast.kind(child), NodeKind::Expr(Expr::Starred { .. }));
        let takes_type = if let NodeKind::Keyword(keyword) = ast.kind(child) {
            let name = keyword.arg.map(|name| ast.identifier(name));
            name.is_some_and(|name| taker.keywords.contains(&name.as_ref()))
        } else {
            counted && at > 0 && taker.positions.contains(&(at - 1))
        };
        walker.visit(child, context.names_types(takes_type));
    }
}
