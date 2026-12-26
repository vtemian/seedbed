use std::collections::{HashMap, HashSet};

use seedbed_project::{DefinitionId, DefinitionKind, ProjectIndex};
use seedbed_python::{Expr, NodeId, NodeKind, NodeList, Pattern, Stmt, TextRange};
use seedbed_python_ast::{Ast, Constant, Field, NodeType};

use crate::diagnostic::{Diagnostics, ProjectDiagnostics};
use crate::rule::{Check, Origin, Rule};
use crate::run::{FileContext, ProjectContext};

const WORD_CLASSES: [&str; 2] = ["StrEnum", "TextChoices"];

const READ: [NodeType; 7] = [
    NodeType::List,
    NodeType::Tuple,
    NodeType::Set,
    NodeType::Dict,
    NodeType::Compare,
    NodeType::MatchValue,
    NodeType::Keyword,
];

pub(crate) const VOCABULARY: Rule = Rule {
    name: "vocabulary",
    summary: "a word of a StrEnum or TextChoices class written as a literal",
    advice: "a word is written once, in its class; everything else names the member",
    origin: Origin::House,
    exempt_roles: &[],
    check: Check::Project(check),
};

struct Word {
    class: (String, String),
    declared: HashSet<usize>,
}

struct Lexicon {
    words: HashMap<String, Word>,
    fields: HashSet<String>,
}

#[derive(Clone, Copy)]
struct Reader<'run> {
    lexicon: &'run Lexicon,
    file: &'run FileContext<'run>,
    at: usize,
}

fn check(project: &ProjectContext<'_>, found: &mut ProjectDiagnostics) {
    let lexicon = Lexicon {
        words: words(project),
        fields: choice_fields(project),
    };
    if lexicon.words.is_empty() {
        return;
    }
    for (at, file) in project.files.iter().enumerate() {
        let reader = Reader {
            lexicon: &lexicon,
            file,
            at,
        };
        for node in file.ast.of_kinds(&READ) {
            reader.check_node(node, found);
        }
    }
}

fn words(project: &ProjectContext<'_>) -> HashMap<String, Word> {
    let mut words: HashMap<String, Word> = HashMap::new();
    let heirs = WORD_CLASSES.map(|base| (base, heirs(project.index, base)));
    for (id, definition) in project.index.definitions() {
        if definition.kind != DefinitionKind::Class {
            continue;
        }
        let Some((base, _)) = heirs.iter().find(|(_, heirs)| heirs.contains(&id)) else {
            continue;
        };
        let at = definition.file.at();
        let file = &project.files[at];
        let short = file.ast.dotted_name(definition.node).unwrap_or_default();
        let class = (definition.name.clone(), short);
        for word in members(file, definition.node, base) {
            let known = words.entry(word).or_insert_with(|| Word {
                class: class.clone(),
                declared: HashSet::new(),
            });
            known.declared.insert(at);
            if class < known.class {
                known.class = class.clone();
            }
        }
    }
    declare_doubtful(project, &mut words);
    words
}

fn declare_doubtful(project: &ProjectContext<'_>, words: &mut HashMap<String, Word>) {
    for id in project.index.doubtful() {
        let definition = project.index.definition(id);
        let at = definition.file.at();
        let file = &project.files[at];
        let found = WORD_CLASSES
            .iter()
            .flat_map(|base| members(file, definition.node, base));
        for word in found {
            if let Some(known) = words.get_mut(&word) {
                known.declared.insert(at);
            }
        }
    }
}

fn heirs(index: &ProjectIndex, wanted: &str) -> HashSet<DefinitionId> {
    let bases = index.definitions().flat_map(|(_, one)| &one.bases);
    let mut names: Vec<&str> = bases
        .flat_map(|base| &base.names)
        .map(String::as_str)
        .filter(|name| name.rsplit('.').next() == Some(wanted))
        .collect();
    names.sort_unstable();
    names.dedup();
    index.descendants(&names)
}

fn members(file: &FileContext<'_>, class: NodeId, base: &str) -> Vec<String> {
    let NodeKind::Stmt(Stmt::ClassDef { body, .. }) = file.ast.kind(class) else {
        return Vec::new();
    };
    let statements = file.ast.list(*body).iter();
    statements
        .filter_map(|statement| member(file, *statement, base))
        .filter(|word| !word.is_empty())
        .collect()
}

fn member(file: &FileContext<'_>, statement: NodeId, base: &str) -> Option<String> {
    let (target, value) = assigned(file.ast, statement)?;
    let NodeKind::Expr(Expr::Name { id, .. }) = file.ast.kind(target) else {
        return None;
    };
    let name = file.ast.identifier(*id);
    if name.starts_with('_') {
        return None;
    }
    if is_auto(file, value) {
        if base == "StrEnum" {
            return Some(name.to_lowercase());
        }
        return Some(name.into_owned());
    }
    let first = if let NodeKind::Expr(Expr::Tuple { elts, .. }) = file.ast.kind(value) {
        *file.ast.list(*elts).first()?
    } else {
        value
    };
    text(file.ast, first)
}

fn assigned(ast: &Ast, statement: NodeId) -> Option<(NodeId, NodeId)> {
    if let NodeKind::Stmt(Stmt::Assign { targets, value, .. }) = ast.kind(statement) {
        return Some((*ast.list(*targets).first()?, *value));
    }
    let NodeKind::Stmt(Stmt::AnnAssign { target, value, .. }) = ast.kind(statement) else {
        return None;
    };
    Some((*target, (*value)?))
}

fn is_auto(file: &FileContext<'_>, value: NodeId) -> bool {
    let name = file.semantic.callee(file.ast, value);
    name.is_some_and(|name| name.is("enum.auto"))
}

fn text(ast: &Ast, node: NodeId) -> Option<String> {
    let Some(Constant::Text(text)) = ast.constant(node) else {
        return None;
    };
    Some(text.into_owned())
}

fn choice_fields(project: &ProjectContext<'_>) -> HashSet<String> {
    let mut fields = HashSet::new();
    for file in &project.files {
        for node in file.ast.of_kinds(&[NodeType::Assign, NodeType::AnnAssign]) {
            fields.extend(choice_field(file.ast, node));
        }
    }
    fields
}

fn choice_field(ast: &Ast, statement: NodeId) -> Option<String> {
    let (target, value) = assigned(ast, statement)?;
    let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(target) else {
        return None;
    };
    let NodeKind::Expr(Expr::Call { .. }) = ast.kind(value) else {
        return None;
    };
    ast.children(value)
        .any(|child| is_choices(ast, child))
        .then(|| ast.identifier(*id).into_owned())
}

fn is_choices(ast: &Ast, child: NodeId) -> bool {
    let NodeKind::Keyword(keyword) = ast.kind(child) else {
        return false;
    };
    keyword
        .arg
        .is_some_and(|arg| ast.identifier(arg) == "choices")
        && matches!(
            ast.kind(keyword.value),
            NodeKind::Expr(Expr::Attribute { attr, .. }) if ast.identifier(*attr) == "choices"
        )
}

impl<'run> Reader<'run> {
    fn check_node(self, node: NodeId, found: &mut Diagnostics) {
        let ast = self.file.ast;
        let kind = ast.kind(node);
        if let NodeKind::Expr(
            Expr::List { elts, .. } | Expr::Tuple { elts, .. } | Expr::Set { elts },
        ) = kind
        {
            self.repeats(node, &self.listed(*elts), found);
        }
        if matches!(kind, NodeKind::Expr(Expr::Dict { .. })) {
            let keys = ast
                .children(node)
                .filter(|child| ast.field(*child) == Some(Field::Keys));
            let words: Vec<_> = keys.filter_map(|key| self.word(key)).collect();
            self.repeats(node, &words, found);
        }
        if let NodeKind::Expr(Expr::Compare {
            left, comparators, ..
        }) = kind
        {
            let mut sides = std::iter::once(left).chain(ast.list(*comparators));
            let spelled = sides.find_map(|side| self.spelled_once(*side));
            self.spells(node, spelled, found);
        }
        if let NodeKind::Pattern(Pattern::MatchValue { value }) = kind {
            self.spells(node, self.word(*value), found);
        }
        if let NodeKind::Keyword(keyword) = kind
            && keyword.arg.is_some_and(|arg| self.is_choice_lookup(arg))
        {
            self.spells(node, self.spelled_once(keyword.value), found);
        }
    }

    fn is_choice_lookup(self, arg: TextRange) -> bool {
        let arg = self.file.ast.identifier(arg);
        let field = arg.split("__").next().unwrap_or_default();
        self.lexicon.fields.contains(field)
    }

    fn word(self, node: NodeId) -> Option<(String, &'run Word)> {
        let text = text(self.file.ast, node)?;
        let word = self.lexicon.words.get(&text)?;
        (!word.declared.contains(&self.at)).then_some((text, word))
    }

    fn listed(self, elements: NodeList) -> Vec<(String, &'run Word)> {
        let elements = self.file.ast.list(elements).iter();
        elements.filter_map(|element| self.word(*element)).collect()
    }

    fn spelled_once(self, node: NodeId) -> Option<(String, &'run Word)> {
        let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. } | Expr::Set { elts }) =
            self.file.ast.kind(node)
        else {
            return self.word(node);
        };
        let mut words = self.listed(*elts);
        (words.len() == 1).then(|| words.pop()).flatten()
    }

    fn repeats(self, node: NodeId, words: &[(String, &Word)], found: &mut Diagnostics) {
        let [(_, first), _, ..] = words else {
            return;
        };
        let class = &first.class.1;
        let message = format!("literal repeats words of `{class}`; read them from the class");
        self.push(node, message, found);
    }

    fn spells(self, node: NodeId, spelled: Option<(String, &Word)>, found: &mut Diagnostics) {
        if let Some((text, word)) = spelled {
            let class = &word.class.1;
            let message = format!("`{text}` is a word of `{class}`; name the member");
            self.push(node, message, found);
        }
    }

    fn push(self, node: NodeId, message: String, found: &mut Diagnostics) {
        match self.file.ast.enclosing_dotted_name(node) {
            Some(subject) => found.push_named(self.file, node, &subject, message),
            None => found.push(self.file, node, message),
        }
    }
}
