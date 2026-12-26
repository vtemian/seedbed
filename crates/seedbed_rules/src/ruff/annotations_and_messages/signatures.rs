use seedbed_python::{Arguments, NodeId, NodeKind, Stmt, TextRange};
use seedbed_python_ast::NodeType;

use crate::ruff::definition_visibility::{
    self, Definition, DefinitionKind, Definitions, decorators,
};
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ReturnGroup {
    ClassMethod,
    StaticMethod,
    Special,
    Public,
    Private,
}

pub(super) struct Signature<'file> {
    definition: Definition,
    pub(super) name: TextRange,
    pub(super) arguments: &'file Arguments,
    pub(super) returns: Option<NodeId>,
}

impl Signature<'_> {
    pub(super) fn named_parameters(&self, file: &FileContext<'_>) -> impl Iterator<Item = NodeId> {
        let ast = file.ast;
        let skipped = self.definition.kind == DefinitionKind::Method
            && !self.is_decorated(file, "staticmethod");
        let lists = [
            self.arguments.posonlyargs,
            self.arguments.args,
            self.arguments.kwonlyargs,
        ];
        lists
            .into_iter()
            .flat_map(|list| ast.list(list).iter().copied())
            .skip(usize::from(skipped))
    }

    pub(super) fn is_override(&self, file: &FileContext<'_>) -> bool {
        definition_visibility::is_typing_decorated(file, self.definition.node, "override")
    }

    fn is_decorated(&self, file: &FileContext<'_>, builtin: &str) -> bool {
        definition_visibility::is_builtin_decorated(file, self.definition.node, builtin)
    }

    fn return_group(
        &self,
        file: &FileContext<'_>,
        definitions: &Definitions<'_, '_>,
    ) -> ReturnGroup {
        let is_method = self.definition.kind == DefinitionKind::Method;
        if is_method && self.is_decorated(file, "classmethod") {
            return ReturnGroup::ClassMethod;
        }
        if is_method && self.is_decorated(file, "staticmethod") {
            return ReturnGroup::StaticMethod;
        }
        if is_method && definition_visibility::is_magic(&file.ast.identifier(self.name)) {
            return ReturnGroup::Special;
        }
        if definitions.is_public(self.definition) {
            ReturnGroup::Public
        } else {
            ReturnGroup::Private
        }
    }
}

pub(super) fn has_bare_parameter(file: &FileContext<'_>) -> bool {
    let ast = file.ast;
    ast.of_kind(NodeType::Arg)
        .any(|node| matches!(ast.kind(node), NodeKind::Arg(arg) if arg.annotation.is_none()))
}

pub(super) fn has_annotation(file: &FileContext<'_>) -> bool {
    let ast = file.ast;
    let annotated = ast
        .of_kind(NodeType::Arg)
        .any(|node| matches!(ast.kind(node), NodeKind::Arg(arg) if arg.annotation.is_some()));
    annotated
        || ast
            .functions()
            .any(|node| returns(ast.kind(node)).is_some())
}

fn returns(kind: &NodeKind) -> Option<NodeId> {
    let NodeKind::Stmt(Stmt::FunctionDef { returns, .. } | Stmt::AsyncFunctionDef { returns, .. }) =
        kind
    else {
        return None;
    };
    *returns
}

pub(super) fn checked<'file>(file: &FileContext<'file>) -> Vec<Signature<'file>> {
    if file.ast.functions().next().is_none() {
        return Vec::new();
    }
    checked_among(file, &Definitions::new(file))
}

pub(super) fn without_return(file: &FileContext<'_>, wanted: ReturnGroup) -> Vec<TextRange> {
    let ast = file.ast;
    if ast
        .functions()
        .all(|node| returns(ast.kind(node)).is_some())
    {
        return Vec::new();
    }
    let definitions = Definitions::new(file);
    checked_among(file, &definitions)
        .into_iter()
        .filter(|signature| signature.returns.is_none())
        .filter(|signature| signature.return_group(file, &definitions) == wanted)
        .map(|signature| signature.name)
        .collect()
}

fn checked_among<'file>(
    file: &FileContext<'file>,
    definitions: &Definitions<'_, '_>,
) -> Vec<Signature<'file>> {
    let mut found = Vec::new();
    let mut overloaded = None;
    for definition in definitions.in_ruff_order() {
        let Some(signature) = signature(file, definition) else {
            overloaded = None;
            continue;
        };
        let name = file.ast.identifier(signature.name);
        let is_overload = !decorators(file.ast, definition.node).is_empty()
            && definition_visibility::is_typing_decorated(file, definition.node, "overload");
        if is_overload || overloaded.as_ref() != Some(&name) {
            found.push(signature);
        }
        overloaded = is_overload.then_some(name);
    }
    found
}

fn signature<'file>(file: &FileContext<'file>, definition: Definition) -> Option<Signature<'file>> {
    let ast = file.ast;
    let NodeKind::Stmt(
        Stmt::FunctionDef {
            name,
            args,
            returns,
            ..
        }
        | Stmt::AsyncFunctionDef {
            name,
            args,
            returns,
            ..
        },
    ) = ast.kind(definition.node)
    else {
        return None;
    };
    let NodeKind::Arguments(arguments) = ast.kind(*args) else {
        return None;
    };
    Some(Signature {
        definition,
        name: *name,
        arguments,
        returns: *returns,
    })
}
