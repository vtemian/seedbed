mod annotation;
mod block;
mod children;
mod comment;
mod definitions;
mod index;
mod kinds;
mod literal;
mod nfkc;
mod node_type;
mod number;
mod string;
mod text;

use std::borrow::Cow;
use std::string::FromUtf8Error;

use seedbed_python::{
    CmpOperator, CmpOperatorList, Expr, LexError, Literal, LiteralKind, NodeId, NodeKind, NodeList,
    OptionalNodeList, ParseError, Stmt, TextRange, Token, Tree, parse_checked, tokenize,
};

pub use annotation::Annotation;
pub use block::{Block, BlockName};
pub use children::Field;
pub use comment::{Comment, Placement};
pub use definitions::Definitions;
pub use literal::Constant;
pub use node_type::NodeType;
pub use number::Integer;
pub use text::{LineIndex, Position};

use index::{Entry, Index, position};
use string::Strings;

pub enum SyntaxError {
    Lex(LexError),
    Parse(ParseError),
}

impl SyntaxError {
    #[must_use]
    pub fn offset(&self) -> usize {
        match self {
            SyntaxError::Lex(error) => lex_offset(*error),
            SyntaxError::Parse(
                ParseError::InvalidSyntax { offset } | ParseError::TooDeep { offset },
            ) => *offset,
            SyntaxError::Parse(ParseError::TooLarge) => 0,
        }
    }
}

fn lex_offset(error: LexError) -> usize {
    match error {
        LexError::UnexpectedByte { offset }
        | LexError::NullByte { offset }
        | LexError::UnsupportedEncoding { offset }
        | LexError::InconsistentTabs { offset }
        | LexError::TooManyIndentLevels { offset }
        | LexError::IndentTooWide { offset }
        | LexError::InconsistentDedent { offset }
        | LexError::UnmatchedBracket { offset }
        | LexError::UnclosedBracket { offset }
        | LexError::TooManyNestedBrackets { offset }
        | LexError::TooManyNestedStrings { offset }
        | LexError::TooManyNestedFields { offset } => offset,
    }
}

pub struct SyntaxFailure {
    pub source: Vec<u8>,
    pub error: SyntaxError,
}

pub struct Ast {
    source: String,
    tokens: Vec<Token>,
    tree: Tree,
    index: Index,
    raw_middles: Vec<usize>,
}

impl Ast {
    pub fn read(source: Vec<u8>) -> Result<Self, SyntaxFailure> {
        let (tokens, tree) = match analyse(&source) {
            Ok(found) => found,
            Err(error) => return Err(SyntaxFailure { source, error }),
        };
        let source = String::from_utf8(source).map_err(not_utf_8)?;
        Ok(Self::new(source, tokens, tree))
    }

    pub(crate) fn new(source: String, tokens: Vec<Token>, tree: Tree) -> Self {
        Self {
            index: Index::new(&tree),
            raw_middles: string::raw_middles(&source, &tokens),
            source,
            tokens,
            tree,
        }
    }

    #[must_use]
    pub fn source(&self) -> &str {
        &self.source
    }

    #[must_use]
    pub fn tokens(&self) -> &[Token] {
        &self.tokens
    }

    #[must_use]
    pub fn tree(&self) -> &Tree {
        &self.tree
    }

    #[must_use]
    pub fn root(&self) -> NodeId {
        self.tree.root
    }

    #[must_use]
    pub fn kind(&self, id: NodeId) -> &NodeKind {
        &self.tree.nodes[position(id.0)].kind
    }

    #[must_use]
    pub fn range(&self, id: NodeId) -> TextRange {
        self.tree.nodes[position(id.0)].range
    }

    #[must_use]
    pub fn list(&self, list: NodeList) -> &[NodeId] {
        let start = position(list.start);
        &self.tree.lists[start..start + position(list.len)]
    }

    #[must_use]
    pub fn operators(&self, list: CmpOperatorList) -> &[CmpOperator] {
        let start = position(list.start);
        &self.tree.cmp_operators[start..start + position(list.len)]
    }

    #[must_use]
    pub fn optional_list(&self, list: OptionalNodeList) -> &[Option<NodeId>] {
        let start = position(list.start);
        &self.tree.optional_lists[start..start + position(list.len)]
    }

    #[must_use]
    pub fn text(&self, range: TextRange) -> &str {
        self.source.get(range.start..range.end).unwrap_or_default()
    }

    #[must_use]
    pub fn identifier(&self, range: TextRange) -> Cow<'_, str> {
        text::identifier(self.text(range))
    }

    #[must_use]
    pub fn literal_text(&self, range: TextRange) -> Cow<'_, str> {
        self.strings().text(range)
    }

    #[must_use]
    pub fn constant(&self, id: NodeId) -> Option<Constant<'_>> {
        let literal = self.literal(id)?;
        let text = self.text(literal.range);
        Some(literal::constant(&self.strings(), literal, text))
    }

    #[must_use]
    pub fn quoted_annotation(&self, id: NodeId) -> Option<Annotation> {
        let literal = self.literal(id)?;
        if !matches!(literal.kind, LiteralKind::Str) || self.is_interpolated_piece(id) {
            return None;
        }
        Annotation::read(&self.strings(), literal.range)
    }

    #[must_use]
    pub fn comments(&self) -> Vec<Comment<'_>> {
        comment::comments(self)
    }

    #[must_use]
    pub fn definitions(&self) -> Definitions {
        Definitions::new(self)
    }

    #[must_use]
    pub fn blocks(&self, id: NodeId) -> Vec<Block<'_>> {
        block::blocks(self, id)
    }

    #[must_use]
    pub fn statement_start(&self, id: NodeId) -> usize {
        block::statement_start(self, id)
    }

    fn is_interpolated_piece(&self, id: NodeId) -> bool {
        let inside = self.parent(id).is_some_and(|parent| {
            matches!(
                self.kind(parent),
                NodeKind::Expr(Expr::JoinedStr { .. } | Expr::TemplateStr { .. })
            )
        });
        inside || self.field(id) == Some(Field::FormatSpec)
    }

    fn literal(&self, id: NodeId) -> Option<Literal> {
        if let NodeKind::Expr(Expr::Constant { value, .. }) = self.kind(id) {
            return Some(*value);
        }
        None
    }

    fn strings(&self) -> Strings<'_> {
        Strings {
            source: &self.source,
            tokens: &self.tokens,
            raw_middles: &self.raw_middles,
        }
    }

    pub fn nodes(&self) -> impl Iterator<Item = NodeId> + '_ {
        self.index.nodes()
    }

    pub fn of_kind(&self, kind: NodeType) -> impl Iterator<Item = NodeId> + '_ {
        self.index.of_kind(kind)
    }

    pub fn of_kinds(&self, kinds: &[NodeType]) -> impl Iterator<Item = NodeId> + use<'_> {
        self.index.of_kinds(kinds)
    }

    pub fn children(&self, parent: NodeId) -> impl Iterator<Item = NodeId> + '_ {
        self.index.children(parent)
    }

    #[must_use]
    pub fn position(&self, id: NodeId) -> Option<usize> {
        self.index.position_of(id)
    }

    #[must_use]
    pub fn contains(&self, id: NodeId) -> bool {
        self.index.entry(id).is_some()
    }

    #[must_use]
    pub fn parent(&self, id: NodeId) -> Option<NodeId> {
        self.index.entry(id).and_then(Entry::parent)
    }

    #[must_use]
    pub fn field(&self, id: NodeId) -> Option<Field> {
        self.index.entry(id).and_then(Entry::field)
    }

    #[must_use]
    pub fn enclosing_statement(&self, id: NodeId) -> Option<NodeId> {
        self.index.entry(id)?.statement
    }

    #[must_use]
    pub fn enclosing_function(&self, id: NodeId) -> Option<NodeId> {
        self.index.entry(id)?.function
    }

    #[must_use]
    pub fn enclosing_class(&self, id: NodeId) -> Option<NodeId> {
        self.index.entry(id)?.class
    }

    pub fn functions(&self) -> impl Iterator<Item = NodeId> + '_ {
        self.of_kinds(&[NodeType::FunctionDef, NodeType::AsyncFunctionDef])
    }

    #[must_use]
    pub fn function_name(&self, function: NodeId) -> Option<Cow<'_, str>> {
        if let NodeKind::Stmt(
            Stmt::FunctionDef { name, .. } | Stmt::AsyncFunctionDef { name, .. },
        ) = self.kind(function)
        {
            return Some(self.identifier(*name));
        }
        None
    }

    #[must_use]
    pub fn dotted_name(&self, definition: NodeId) -> Option<String> {
        let mut names = vec![self.definition_name(definition)?];
        let mut current = definition;
        while let Some(outer) = self.enclosing_definition(current) {
            names.extend(self.definition_name(outer));
            current = outer;
        }
        names.reverse();
        Some(names.join("."))
    }

    #[must_use]
    pub fn enclosing_dotted_name(&self, id: NodeId) -> Option<String> {
        self.dotted_name(self.enclosing_definition(id)?)
    }

    fn enclosing_definition(&self, id: NodeId) -> Option<NodeId> {
        [self.enclosing_function(id), self.enclosing_class(id)]
            .into_iter()
            .flatten()
            .max_by_key(|definition| self.position(*definition))
    }

    fn definition_name(&self, id: NodeId) -> Option<Cow<'_, str>> {
        if let NodeKind::Stmt(Stmt::ClassDef { name, .. }) = self.kind(id) {
            return Some(self.identifier(*name));
        }
        self.function_name(id)
    }

    #[must_use]
    pub fn opens_scope(&self, id: NodeId) -> bool {
        let kind = self.kind(id);
        index::is_function(kind)
            || index::is_class(kind)
            || matches!(kind, NodeKind::Expr(Expr::Lambda { .. }))
    }

    #[must_use]
    pub fn is_sole_orelse_if(&self, parent: NodeId, child: NodeId) -> bool {
        let NodeKind::Stmt(Stmt::If { orelse, .. }) = self.kind(parent) else {
            return false;
        };
        orelse.len == 1
            && self.tree.lists[position(orelse.start)].0 == child.0
            && matches!(self.kind(child), NodeKind::Stmt(Stmt::If { .. }))
    }
}

fn analyse(source: &[u8]) -> Result<(Vec<Token>, Tree), SyntaxError> {
    let tokens = tokenize(source).map_err(SyntaxError::Lex)?;
    let tree = parse_checked(source, &tokens).map_err(SyntaxError::Parse)?;
    Ok((tokens, tree))
}

fn not_utf_8(error: FromUtf8Error) -> SyntaxFailure {
    let offset = error.utf8_error().valid_up_to();
    SyntaxFailure {
        source: error.into_bytes(),
        error: SyntaxError::Lex(LexError::UnexpectedByte { offset }),
    }
}
