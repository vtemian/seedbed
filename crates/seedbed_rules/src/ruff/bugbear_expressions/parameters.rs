use seedbed_python::{Arguments, NodeId, NodeKind};
use seedbed_python_ast::Ast;

pub(super) struct Defaulted {
    pub(super) annotation: Option<NodeId>,
    pub(super) default: NodeId,
}

pub(super) fn with_defaults(ast: &Ast, arguments: &Arguments) -> impl Iterator<Item = Defaulted> {
    let positional = ast
        .list(arguments.posonlyargs)
        .iter()
        .chain(ast.list(arguments.args));
    let defaults = ast.list(arguments.defaults);
    let total = ast.list(arguments.posonlyargs).len() + ast.list(arguments.args).len();
    let positional = positional
        .skip(total.saturating_sub(defaults.len()))
        .zip(defaults.iter().copied().map(Some));
    let keyword = ast
        .list(arguments.kwonlyargs)
        .iter()
        .zip(ast.optional_list(arguments.kw_defaults).iter().copied());
    positional
        .chain(keyword)
        .filter_map(|(parameter, default)| {
            let NodeKind::Arg(arg) = ast.kind(*parameter) else {
                return None;
            };
            Some(Defaulted {
                annotation: arg.annotation,
                default: default?,
            })
        })
}
