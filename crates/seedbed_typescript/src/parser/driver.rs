pub use self::memory::sufficient_depth;
use self::memory::{Attempt, Memory};
use self::tokens::Tokens;
use crate::parser::reader::{Input, scan};
use alloc::boxed::Box;
mod accessor_signature;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/accessor_signature_tests.rs"]
mod accessor_signature_tests;
mod ambient;
mod angle;
mod annotation;
mod array;
mod array_binding;
mod arrow;
mod arrow_probe;
mod arrow_read;
mod assignment;
mod atom;
mod attribute_entry;
mod binary;
mod binding_element;
mod binding_property;
mod block;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/block_tests.rs"]
mod block_tests;
mod branch;
mod callable;
mod case_list;
mod chain;
mod class_body;
mod class_definition;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/class_definition_tests.rs"]
mod class_definition_tests;
mod class_element;
mod class_field;
mod class_special;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/class_tests.rs"]
mod class_tests;
mod comma;
mod compound;
mod concise;
mod conditional;
mod conditional_type;
mod constructor;
mod constructor_word;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/container_cursor_tests.rs"]
mod container_cursor_tests;
mod control;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/control_tests.rs"]
mod control_tests;
mod cursor;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/cursor_tests.rs"]
mod cursor_tests;
mod declaration;
mod declaration_ahead;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/declaration_tests.rs"]
mod declaration_tests;
mod declarations;
mod decorator;
mod decorators;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/doc_stack_tests.rs"]
mod doc_stack_tests;
mod enumeration;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/enumeration_tests.rs"]
mod enumeration_tests;
mod export_value;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/expression_cursor_tests.rs"]
mod expression_cursor_tests;
mod expression_statement;
mod external;
mod for_binding;
mod for_loop;
mod function_signature;
mod functions;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/functions_tests.rs"]
mod functions_tests;
mod generic_arrow_head;
mod groups;
mod groups_join;
mod groups_static;
mod handlers;
mod heritage;
mod heritage_clause;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/heritage_clause_tests.rs"]
mod heritage_clause_tests;
mod heritage_look;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/heritage_tests.rs"]
mod heritage_tests;
mod import_attributes;
mod import_body;
mod import_equals;
mod import_options;
mod import_tail;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/import_tests.rs"]
mod import_tests;
mod import_token;
mod import_type;
mod index_signature;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/index_signature_tests.rs"]
mod index_signature_tests;
mod infer;
mod interface;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/interface_tests.rs"]
mod interface_tests;
mod jsdoc;
mod jsdoc_parameters;
mod jsdoc_type;
mod jsx_attribute;
mod jsx_box;
mod jsx_choice;
mod jsx_key;
mod jsx_list;
mod jsx_open;
mod jsx_pair;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/jsx_tests.rs"]
mod jsx_tests;
mod jump_value;
mod key;
mod list;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/loop_tests.rs"]
mod loop_tests;
mod loops;
mod mapped;
mod mapped_body;
mod mapped_parameter;
mod member;
mod member_look;
mod memory;
mod module_attributes;
mod module_block;
mod module_export;
mod module_import;
mod module_path;
mod module_source;
mod module_statement;
mod named_signature;
mod named_space;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/namespace_tests.rs"]
mod namespace_tests;
mod object_binding;
mod object_data;
mod object_entry;
mod object_function;
mod object_marks;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/object_tests.rs"]
mod object_tests;
mod optional;
mod parameter;
mod parameter_binding;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/parameter_cursor_tests.rs"]
mod parameter_cursor_tests;
mod parameter_probe;
mod paren_arrow;
mod power;
mod predicate;
mod returns;
mod scoped;
mod signature;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/signature_tests.rs"]
mod signature_tests;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/statement_tests.rs"]
mod statement_tests;
mod statements;
mod static_import;
mod switch;
mod template;
mod this_parameter;
mod tokens;
mod tuple;
mod tuple_label;
mod type_ahead;
mod type_alias;
mod type_alias_body;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/type_alias_body_tests.rs"]
mod type_alias_body_tests;
#[cfg(test)]
#[path = "../../tests/unit/parser/driver/type_alias_tests.rs"]
mod type_alias_tests;
mod type_close;
mod type_declaration;
mod type_doc;
mod type_fallback;
mod type_group;
mod type_member;
mod type_members;
mod type_operator;
mod type_parameter;
mod type_parameter_modifiers;
mod type_parameter_name;
mod type_postfix;
mod type_predicate;
mod type_primary;
mod type_query;
mod type_reference;
mod type_series;
mod unary;
mod variable;
mod variable_statement;
mod yield_expression;

use alloc::vec::Vec;

use self::array_binding::Owner;
use self::binary::Level;
use self::template::Flavor;
use crate::error::ParseError;
use crate::parser::dispatch::{StageError, Value, read_rule};
use crate::parser::full::{Context, Kind, Node, NodeId, Parsed, Parser, Request};
use crate::parser::rule::{AccessRule, ChainRule, DelimitedRule, ItemsRule, NodeRule, Rule};
use crate::text::Span;
use crate::token::{Goal, Token, TokenKind};

type Reply = Result<Value, StageError>;

#[derive(Clone, Copy)]
enum Next {
    Primary(atom::Alternative),
    TypePrimary(type_primary::Alternative),
    UnaryAssertion(bool),
    UnaryFallback(bool),
    TypePostfix,
    BindingArray,
    BindingObject,
    AwaitUsing,
    PropertyPrivate,
    PropertyIdentifier,
    ConstructorType,
    ConditionalType,
    StatementBlock,
    StatementVariable,
    StatementDeclaration,
    StatementIf,
    StatementLabel,
    StatementBreak,
    StatementContinue,
    StatementReturn,
    StatementThrow,
    StatementWith,
    StatementDebugger,
    StatementIteration,
    StatementSwitch,
    StatementTry,
    StatementExpression,
    ForExpression,
    IterationDo,
    IterationFor,
    ModuleAmbient,
    ModuleGlobal,
    TupleElement,
}

enum ModuleFrame {
    Ambient(ambient::Lead),
    Block(module_block::Head),
    Segment(named_space::Head),
    Named(named_space::Head),
    Source(module_source::Head, usize),
    Attributes(module_source::Source),
    ImportEquals(import_equals::Target),
    Reference(Request),
    External(module_statement::Lead, usize),
    ExportValue(module_statement::Lead, bool, usize),
}

enum TypeFrame {
    Enumeration(enumeration::Phase),
    Interface(interface::Phase),
    Heritage(heritage::Phase),
    Alias(type_alias::Phase),
    DocList(list::Head),
    DocParameter(jsdoc_parameters::Lead),
    DocPath(jsdoc_type::Head),
    DocTyped(jsdoc_type::Head, Option<Span>),
    DocSignature(jsdoc::Lead),
    DocResult(jsdoc::Lead, crate::parser::full::Items, usize),
    TypeLiteral(usize, Span, Context),
    TypeBound(type_parameter::Operand),
    ParameterType(type_parameter::Head, type_parameter::Phase, usize),
    TupleOptional,
    TupleOperand(tuple::Head),
    TupleItem(list::Head),
    ImportPlain(Request),
    ImportOf(usize, usize, Context),
    ImportOperand(import_body::Lead),
    ImportOptions(import_body::Lead, cursor::Read),
    ImportArguments(import_tail::Head, Option<NodeId>),
    Options(usize, usize, bool),
    Attribute(attribute_entry::Head),
    Attached(type_reference::Head),
    Angle(angle::Site, list::Head),
    MemberPreview(member::Prefix, usize),
    MemberStrict(member::Prefix, usize),
    Check(usize, Request),
    Conditional(conditional_type::Head, conditional_type::Phase),
    Group(type_group::Head),
    MappedConstraint(mapped_parameter::Head),
    MappedKey(mapped::Opening, usize),
    MappedName(mapped_body::Key, usize),
    MappedAnnotation(mapped_body::Body, usize),
    MappedMembers(mapped_body::Tail),
    DocOperand(type_doc::Head, bool),
    Keyword(Request),
    PrimaryReference(Request),
    AbsentName(type_fallback::Head),
    AbsentArgs(type_fallback::Head),
    Predicate(type_predicate::Head, usize),
    Series(type_series::Head, type_series::Phase),
    Operand(type_operator::Head),
    Infer(infer::Head, infer::Phase),
    Postfix(type_postfix::Head),
    Index(type_postfix::Prefix, usize),
}

enum SignatureFrame {
    TypeMembers(list::Head),
    MemberSignature(Request),
    MemberBody(Request, parameter::Front, type_member::Phase),
    Named(named_signature::Phase),
    Candidate(Request, object_entry::Candidate),
    ObjectName(object_function::Lead),
    FieldKey(object_data::Lead, bool),
    FieldValue(object_data::Head),
    Accessor(accessor_signature::Phase),
    FunctionName(functions::Name),
    Function(function_signature::Phase),
    IndexParameters(index_signature::Lead),
    IndexAnnotation(index_signature::Tail),
    Signature(signature::Phase),
}

enum ParameterFrame {
    ThisType(this_parameter::Head),
    ParameterProbe(parameter_probe::Action, list::Head),
    ParameterThis(Request, parameter::Front),
    ParameterRest(Request, parameter::Front),
    ParameterName(parameter_binding::Prefix),
    ParameterPrivate(parameter_binding::Prefix),
    ParameterAnnotation(parameter_binding::Head),
    ParameterDefault(parameter_binding::Head, Option<Parsed>),
}

enum StatementFrame {
    AfterExport(Request),
    Declaration(declaration::Head, declaration::Part),
    Jump(jump_value::Lead),
    Expression(Request),
    Branch(branch::Lead, branch::Phase),
    Label(Request, usize),
    WithTest(branch::Lead),
    ScopedBody(branch::Lead, NodeId, bool),
    Loop(branch::Lead, loops::Phase),
    ForBinding(Request),
    For(branch::Lead, for_loop::Phase),
    Block(block::Head),
    List(list::Head),
    Control(control::Lead, control::Phase),
    Clause(control::Lead, Option<NodeId>),
    CaseList(list::Head, bool),
    VariableName(usize, Request),
    DeclaratorField(variable::Head, variable::Phase),
    VariableStatement(Request),
}

enum ClassFrame {
    Empty(Request),
    Member(Request, parameter::Front, class_element::Phase),
    Static(class_special::Static),
    Body(list::Head),
    Definition(class_definition::Phase),
    FieldName(usize, Request),
    Field(class_field::Head, class_field::Phase),
}

#[derive(Clone, Copy)]
enum MemberFrame {
    Head(member::Head, member::Choice),
    Call(member::Prefix),
    Property(member::Prefix, usize),
    Element(member::Prefix),
    Tag(member::Prefix),
    Angle(member::Prefix),
    Chain(member::Prefix),
}

#[derive(Clone, Copy)]
enum JsxRule {
    Element,
    Fragment,
    Opening,
    Single,
    Child,
    Children,
    Attribute,
    Attributes,
    Value,
    Expression,
    SpreadAttribute,
    SpreadChild,
}

enum JsxFrame {
    Container(jsx_box::Head),
    AttributeName(usize, Request),
    AttributeValue(jsx_attribute::Head),
    Next(Request, jsx_choice::Next),
    Root(Request, bool),
    Tag(Request, bool),
    TagName(jsx_open::Lead),
    TypeArguments(jsx_open::Lead, Parsed),
    Attributes(jsx_open::Head),
    List(list::Head, jsx_list::Part, Option<usize>),
    Pair(jsx_pair::Lead, jsx_pair::Target),
    Children(jsx_pair::Open),
    Close(jsx_pair::Open, crate::parser::full::Items),
}

fn begin_jsx(src: Input<'_, '_>, state: &mut Parser, q: Request, rule: JsxRule) -> Step {
    if matches!(state.mode, crate::token::Mode::Ts) {
        return failed(ParseError::Miss);
    }
    match rule {
        JsxRule::Element => jsx_pair::start(state, q, jsx_pair::Target::Element),
        JsxRule::Fragment => jsx_pair::start(state, q, jsx_pair::Target::Fragment),
        JsxRule::Opening => jsx_open::start(src, state, q),
        JsxRule::Single => jsx_pair::start(state, q, jsx_pair::Target::Single),
        JsxRule::Child => jsx_choice::child(src, state, q),
        JsxRule::Children => jsx_list::start(state, q, jsx_list::Part::Child),
        JsxRule::Attribute => Step::Call(
            Rule::Node(NodeRule::JsxAttributeName),
            q,
            Frame::Jsx(Box::new(JsxFrame::AttributeName(state.log.checkpoint(), q))),
        ),
        JsxRule::Attributes => jsx_list::start(state, q, jsx_list::Part::Spread),
        JsxRule::Value => jsx_choice::value(src, state, q),
        JsxRule::Expression => jsx_box::start(src, state, q, jsx_box::Form::Container),
        JsxRule::SpreadAttribute => jsx_box::start(src, state, q, jsx_box::Form::Attribute),
        JsxRule::SpreadChild => jsx_box::start(src, state, q, jsx_box::Form::Child),
    }
}

fn resume_jsx(src: Input<'_, '_>, state: &mut Parser, frame: JsxFrame, reply: Reply) -> Step {
    match frame {
        JsxFrame::Container(head) => jsx_box::finish(src, state, head, reply),
        JsxFrame::AttributeName(saved, q) => jsx_attribute::after_name(src, state, saved, q, reply),
        JsxFrame::AttributeValue(head) => jsx_attribute::after_value(src, state, head, reply),
        JsxFrame::Next(q, next) => jsx_choice::after(q, next, reply),
        JsxFrame::Root(q, update) => jsx_choice::root_result(src, state, q, (true, update), reply),
        JsxFrame::Tag(q, update) => jsx_choice::root_result(src, state, q, (false, update), reply),
        JsxFrame::TagName(lead) => jsx_open::after_name(src, state, lead, reply),
        JsxFrame::TypeArguments(lead, name) => jsx_open::after_types(state, lead, name, reply),
        JsxFrame::Attributes(head) => jsx_open::after_attributes(src, state, head, reply),
        JsxFrame::List(head, part, first) => jsx_list::after_item(state, head, part, first, reply),
        JsxFrame::Pair(lead, target) => jsx_pair::after_open(state, lead, target, reply),
        JsxFrame::Children(head) => jsx_pair::after_children(state, head, reply),
        JsxFrame::Close(head, items) => jsx_pair::after_close(src, state, head, items, reply),
    }
}

enum BindingFrame {
    ArrayBinding(list::Head),
    ObjectBinding(list::Head),
    BindingRest(Request, usize),
    BindingName(Request, usize, Option<Parsed>),
    BindingInit(binding_element::Head),
    PropertyRest(Request, usize),
    Shorthand(binding_property::Head, usize),
    PropertyKey(binding_property::Head),
    PropertyTarget(binding_property::Head, Parsed, usize),
}

enum BinaryFrame {
    First(binary::Head),
    Right(binary::Prefix),
    Assertion(binary::Cast),
    AfterType(binary::Prefix),
}

enum Frame {
    Bindings(BindingFrame),
    Jsx(Box<JsxFrame>),
    Members(MemberFrame),
    Classes(Box<ClassFrame>),
    Parameters(Box<ParameterFrame>),
    Statements(StatementFrame),
    Signatures(Box<SignatureFrame>),
    Modules(ModuleFrame),
    Types(Box<TypeFrame>),
    Forward,
    Cut(usize, usize),
    Retry(Request, Next),
    Binary(BinaryFrame),
    ConditionalTest(usize, Request),
    ConditionalTrue(conditional::Middle),
    ConditionalFalse(conditional::Right),
    PowerBase(power::Base),
    PowerRight(power::Prefix),
    UnaryOperand(unary::Head),
    AssertionType(unary::Assertion),
    AssertionOperand(unary::Assertion, NodeId),
    UpdateOperand(Context),
    ChainStart(Request, usize, NodeId),
    Optional(Box<chain::Work>, optional::Branch),
    ConstructorMember(constructor::Head),
    ConstructorArguments(constructor::Head, Parsed),
    ArrayElements(list::Head),
    ArrayLiteral(array::Literal),
    Decorators(list::Head),
    Comma(comma::Owner, list::Head),
    SpreadOperand(array::Spread),
    AfterSpread(Request),
    Bracket(key::Head),
    Group(atom::Head),
    TemplateChild(Flavor, Context),
    TemplateSpans(Flavor, NodeId, list::Head),
    AfterYield(Request),
    AfterArrow(Request),
    ArrowBody(arrow::Head),
    ParenArrow(Box<paren_arrow::Phase>),
    Callable(Box<callable::Phase>),
    Decorator(decorator::Head),
    GroupFirst(Box<groups::Head>),
    GroupTrailing(Box<groups::Middle>),
    AssignmentHead(usize, Request),
    AssignmentOperator(assignment::Head),
    InitializerValue(usize, usize),
    YieldOperand(yield_expression::Head),
}

type Slot = (Frame, Option<usize>, Option<Box<Attempt>>, usize);

struct Stack {
    slots: Vec<Slot>,
    live: usize,
}

impl Stack {
    fn push(&mut self, frame: Slot) {
        if self.live < self.slots.len() {
            self.slots[self.live] = frame;
        } else {
            self.slots.push(frame);
        }
        self.live += 1;
    }

    fn pop(&mut self) -> Option<Slot> {
        if self.live == 0 {
            return None;
        }
        self.live -= 1;
        Some(core::mem::replace(
            &mut self.slots[self.live],
            (Frame::Forward, None, None, 0),
        ))
    }
}

enum Step {
    Call(Rule, Request, Frame),
    Doc(Rule, Request, Frame, usize),
    Done(Reply),
}

fn failed(error: ParseError) -> Step {
    Step::Done(Err(StageError::Parse(error)))
}

fn pending(state: &mut Parser, saved: usize, target: Rule) -> Step {
    state.log.rewind(saved);
    Step::Done(Err(StageError::Pending(target)))
}

fn publish(state: &mut Parser, node: Node) -> Step {
    match state.push(node) {
        Ok(value) => Step::Done(Ok(Value::Node(value))),
        Err(e) => failed(e),
    }
}

fn elision(state: &mut Parser, inner: Request, item: Token) -> Step {
    let stop = item.span.stop;
    if let Err(e) = state.log.push(item) {
        return failed(e);
    }
    let node = Node {
        span: Span {
            start: inner.pos,
            stop: inner.pos,
        },
        context: inner.context,
        kind: Kind::OmittedExpression,
    };
    match state.push(node) {
        Ok(omitted) => Step::Done(Ok(Value::At(omitted, stop))),
        Err(e) => failed(e),
    }
}

fn missing_expression(src: Input<'_, '_>, state: &Parser, pos: usize) -> Step {
    let item = match scan(src, pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    let offset = if item.kind == TokenKind::Eof {
        pos
    } else {
        item.span.start
    };
    failed(ParseError::SyntaxError { offset })
}

fn initializer_target(
    src: Input<'_, '_>,
    state: &mut Parser,
    child: Request,
    saved: usize,
) -> Step {
    if child.context.type_probe {
        let next = match scan(src, child.pos, Goal::Normal, state.mode) {
            Ok(item) => item,
            Err(e) => return failed(ParseError::Lexical(e)),
        };
        if matches!(
            next.kind,
            TokenKind::Comma
                | TokenKind::RightParen
                | TokenKind::RightBracket
                | TokenKind::RightBrace
        ) {
            let item = Node {
                kind: Kind::Identifier,
                context: child.context,
                span: Span {
                    start: child.pos,
                    stop: child.pos,
                },
            };
            return match state.push(item) {
                Ok(name) => Step::Done(Ok(Value::Node(name))),
                Err(e) => failed(e),
            };
        }
    }
    Step::Call(
        Rule::Node(NodeRule::AssignmentExpression),
        child,
        Frame::InitializerValue(saved, child.pos),
    )
}

fn initializer(src: Input<'_, '_>, state: &mut Parser, inner: Request) -> Step {
    let equal = match scan(src, inner.pos, Goal::Normal, state.mode) {
        Ok(item) => item,
        Err(e) => return failed(ParseError::Lexical(e)),
    };
    if equal.kind != TokenKind::Equal {
        return failed(ParseError::Miss);
    }
    let saved = state.log.checkpoint();
    let pos = equal.span.stop;
    if let Err(e) = state.log.push(equal) {
        return failed(e);
    }
    initializer_target(src, state, inner.fresh_assignment(pos), saved)
}

fn retry(q: Request, next: Next) -> Step {
    let (target, frame) = match next {
        Next::Primary(alt) => return atom::retry(q, alt),
        Next::TypePrimary(alt) => return type_primary::retry(q, alt),
        Next::UnaryAssertion(jsx) => (
            NodeRule::TypeAssertion,
            Frame::Retry(q, Next::UnaryFallback(jsx)),
        ),
        Next::UnaryFallback(jsx) => return unary::fallback(q, jsx),
        Next::TypePostfix => return type_operator::postfix(q),
        Next::BindingArray => (
            NodeRule::ArrayBindingPattern,
            Frame::Retry(q, Next::BindingObject),
        ),
        Next::BindingObject => (NodeRule::ObjectBindingPattern, Frame::Forward),
        Next::AwaitUsing => (NodeRule::AwaitUsingDeclaration, Frame::Forward),
        Next::PropertyPrivate => (
            NodeRule::PrivateName,
            Frame::Retry(q, Next::PropertyIdentifier),
        ),
        Next::PropertyIdentifier => (NodeRule::PropertyIdentifier, Frame::Forward),
        Next::ConstructorType => (
            NodeRule::ConstructorType,
            Frame::Retry(q, Next::ConditionalType),
        ),
        Next::ConditionalType => (NodeRule::ConditionalType, Frame::Forward),
        Next::StatementBlock => (NodeRule::Block, Frame::Retry(q, Next::StatementVariable)),
        Next::StatementVariable => (
            NodeRule::VariableStatement,
            Frame::Retry(q, Next::StatementDeclaration),
        ),
        Next::StatementDeclaration => (NodeRule::Declaration, Frame::Retry(q, Next::StatementIf)),
        Next::StatementIf => (NodeRule::IfStatement, Frame::Retry(q, Next::StatementLabel)),
        Next::StatementLabel => (
            NodeRule::LabelledStatement,
            Frame::Retry(q, Next::StatementBreak),
        ),
        Next::StatementBreak => (
            NodeRule::BreakStatement,
            Frame::Retry(q, Next::StatementContinue),
        ),
        Next::StatementContinue => (
            NodeRule::ContinueStatement,
            Frame::Retry(q, Next::StatementReturn),
        ),
        Next::StatementReturn => (
            NodeRule::ReturnStatement,
            Frame::Retry(q, Next::StatementThrow),
        ),
        Next::StatementThrow => (
            NodeRule::ThrowStatement,
            Frame::Retry(q, Next::StatementWith),
        ),
        Next::StatementWith => (
            NodeRule::WithStatement,
            Frame::Retry(q, Next::StatementDebugger),
        ),
        Next::StatementDebugger => (
            NodeRule::DebuggerStatement,
            Frame::Retry(q, Next::StatementIteration),
        ),
        Next::StatementIteration => (
            NodeRule::IterationStatement,
            Frame::Retry(q, Next::StatementSwitch),
        ),
        Next::StatementSwitch => (
            NodeRule::SwitchStatement,
            Frame::Retry(q, Next::StatementTry),
        ),
        Next::StatementTry => (
            NodeRule::TryStatement,
            Frame::Retry(q, Next::StatementExpression),
        ),
        Next::StatementExpression => (NodeRule::ExpressionStatement, Frame::Forward),
        Next::ForExpression => return for_binding::expression(q),
        Next::IterationDo => (NodeRule::DoStatement, Frame::Retry(q, Next::IterationFor)),
        Next::IterationFor => (NodeRule::ForStatement, Frame::Forward),
        Next::ModuleAmbient => (NodeRule::AmbientModule, Frame::Retry(q, Next::ModuleGlobal)),
        Next::ModuleGlobal => (NodeRule::GlobalAugmentation, Frame::Forward),
        Next::TupleElement => (NodeRule::OptionalType, Frame::Forward),
    };
    Step::Call(Rule::Node(target), q, frame)
}

fn enter_secondary(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    inner: Request,
    rule: Rule,
) -> Step {
    match rule {
        Rule::Node(NodeRule::BindingName) => Step::Call(
            Rule::Node(NodeRule::BindingIdentifier),
            inner,
            Frame::Retry(inner, Next::BindingArray),
        ),
        Rule::Node(NodeRule::Statement) => Step::Call(
            Rule::Node(NodeRule::EmptyStatement),
            inner,
            Frame::Retry(inner, Next::StatementBlock),
        ),
        Rule::Node(NodeRule::FunctionBody) => {
            Step::Call(Rule::Node(NodeRule::Block), inner, Frame::Forward)
        }
        Rule::Node(NodeRule::AutoAccessor) => Step::Call(
            Rule::Node(NodeRule::PropertyDeclaration),
            inner,
            Frame::Forward,
        ),
        Rule::Node(NodeRule::IterationStatement) => Step::Call(
            Rule::Node(NodeRule::WhileStatement),
            inner,
            Frame::Retry(inner, Next::IterationDo),
        ),
        Rule::Node(NodeRule::NamespaceBody) => named_space::start(src, state, inner),
        Rule::Node(NodeRule::ModuleBlock) => module_block::start(src, state, inner),
        Rule::Node(NodeRule::AmbientModule) => ambient::quoted(src, state, inner),
        Rule::Node(NodeRule::GlobalAugmentation) => ambient::global(src, state, inner),
        Rule::Node(NodeRule::ModuleDeclaration) => Step::Call(
            Rule::Node(NodeRule::NamespaceBody),
            inner,
            Frame::Retry(inner, Next::ModuleAmbient),
        ),
        Rule::Node(NodeRule::JsxElement) => begin_jsx(src, state, inner, JsxRule::Element),
        Rule::Node(NodeRule::JsxFragment) => begin_jsx(src, state, inner, JsxRule::Fragment),
        Rule::Node(NodeRule::JsxOpeningElement) => begin_jsx(src, state, inner, JsxRule::Opening),
        Rule::Node(NodeRule::JsxSelfClosingElement) => {
            begin_jsx(src, state, inner, JsxRule::Single)
        }
        Rule::Node(NodeRule::JsxChild) => begin_jsx(src, state, inner, JsxRule::Child),
        Rule::Items(ItemsRule::JsxChildren) => begin_jsx(src, state, inner, JsxRule::Children),
        Rule::Node(NodeRule::JsxAttribute) => begin_jsx(src, state, inner, JsxRule::Attribute),
        Rule::Node(NodeRule::JsxAttributes) => begin_jsx(src, state, inner, JsxRule::Attributes),
        Rule::Node(NodeRule::JsxAttributeValue) => begin_jsx(src, state, inner, JsxRule::Value),
        Rule::Node(NodeRule::JsxExpression) => begin_jsx(src, state, inner, JsxRule::Expression),
        Rule::Node(NodeRule::JsxSpreadAttribute) => {
            begin_jsx(src, state, inner, JsxRule::SpreadAttribute)
        }
        Rule::Node(NodeRule::JsxSpreadChild) => begin_jsx(src, state, inner, JsxRule::SpreadChild),
        Rule::Items(ItemsRule::DecoratorList) => decorators::start(state, inner),
        Rule::Items(ItemsRule::TypeMemberList) => type_members::start(src, state, inner),
        Rule::Node(NodeRule::TupleElementType) => Step::Call(
            Rule::Node(NodeRule::RestType),
            inner,
            Frame::Retry(inner, Next::TupleElement),
        ),
        Rule::Node(NodeRule::OptionalType) => tuple::optional(inner),
        Rule::Node(NodeRule::RestType) => tuple::rest(src, state, inner),
        Rule::Node(NodeRule::NamedTupleMember) => tuple_label::named(src, state, inner),
        Rule::Node(NodeRule::TupleElement) => tuple_label::element(src, state, inner),
        Rule::Node(NodeRule::TemplateExpression) => {
            template::start(src, state, inner, Flavor::Ordinary)
        }
        Rule::Node(NodeRule::TaggedTemplate) => template::start(src, state, inner, Flavor::Tagged),
        Rule::Node(NodeRule::TemplateLiteralType) => {
            template::start(src, state, inner, Flavor::Type)
        }
        Rule::Node(NodeRule::TemplateSpan) => template::span(inner, Flavor::Ordinary),
        Rule::Node(NodeRule::TaggedTemplateSpan) => template::span(inner, Flavor::Tagged),
        Rule::Node(NodeRule::TemplateTypeSpan) => template::span(inner, Flavor::Type),
        Rule::Node(NodeRule::DecoratorExpression) => decorator::expression(inner),
        Rule::Node(NodeRule::Decorator) => decorator::start(src, state, inner),
        Rule::Node(NodeRule::ArrowFunction) => arrow::start(src, state, inner),
        Rule::Node(_)
        | Rule::Items(_)
        | Rule::Delimited(_)
        | Rule::Access(_)
        | Rule::Chain(_)
        | Rule::Terminator(_) => enter_types(src, state, request, inner, rule),
    }
}

fn enter_statements(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    inner: Request,
    rule: Rule,
) -> Step {
    match rule {
        Rule::Node(NodeRule::InterfaceDeclaration) => interface::start(src, state, inner),
        Rule::Node(NodeRule::VariableStatement) => {
            variable_statement::start(src, state.mode, inner)
        }
        Rule::Node(NodeRule::DeclarationList) => declarations::start(src, state, inner),
        Rule::Node(NodeRule::UsingDeclaration) => {
            declarations::using_declaration(src, state, inner)
        }
        Rule::Node(NodeRule::AwaitUsingDeclaration) => declarations::await_using(src, state, inner),
        Rule::Node(NodeRule::VariableDeclaration) => variable::start(state, inner),
        Rule::Node(NodeRule::ReturnStatement) => jump_value::start(src, state, inner, false),
        Rule::Node(NodeRule::ThrowStatement) => jump_value::start(src, state, inner, true),
        Rule::Node(NodeRule::ExpressionStatement) => {
            expression_statement::start(src, state.mode, inner)
        }
        Rule::Node(NodeRule::IfStatement) => branch::start(src, state, inner),
        Rule::Node(NodeRule::LabelledStatement) => scoped::label(state, inner),
        Rule::Node(NodeRule::WithStatement) => scoped::with_start(src, state, inner),
        Rule::Node(NodeRule::WhileStatement) => loops::start(src, state, inner, false),
        Rule::Node(NodeRule::DoStatement) => loops::start(src, state, inner, true),
        Rule::Node(NodeRule::ForBinding) => for_binding::start(src, state.mode, inner),
        Rule::Node(NodeRule::ForInit) => for_binding::initial(inner),
        Rule::Node(NodeRule::ForStatement) => for_loop::start(src, state, inner),
        Rule::Node(NodeRule::StatementListItem) => declaration_ahead::item(src, state.mode, inner),
        Rule::Node(NodeRule::ExportedDeclaration) => declaration::grouped(state, inner, true),
        Rule::Node(NodeRule::Declaration) => declaration_ahead::declaration(src, state.mode, inner),
        Rule::Node(NodeRule::Block) => block::start(src, state, inner),
        Rule::Items(ItemsRule::File) => {
            Step::Call(Rule::Items(ItemsRule::StatementList), inner, Frame::Forward)
        }
        Rule::Items(ItemsRule::StatementList) => statements::start(state, inner),
        Rule::Node(NodeRule::CaseClause) => control::start(src, state, inner, control::Entry::Case),
        Rule::Node(NodeRule::DefaultClause) => {
            control::start(src, state, inner, control::Entry::Default)
        }
        Rule::Node(NodeRule::CaseBlock) => case_list::start(src, state, inner),
        Rule::Node(NodeRule::SwitchStatement) => {
            control::start(src, state, inner, control::Entry::Switch)
        }
        Rule::Node(NodeRule::CatchClause) => {
            control::start(src, state, inner, control::Entry::Catch)
        }
        Rule::Node(NodeRule::FinallyClause) => {
            control::start(src, state, inner, control::Entry::Finally)
        }
        Rule::Node(NodeRule::TryStatement) => {
            control::start(src, state, inner, control::Entry::Try)
        }
        Rule::Node(NodeRule::TypeAliasDeclaration) => type_alias::start(src, state, inner),
        Rule::Node(NodeRule::TypeAliasBody) => type_alias_body::start(src, state, inner),
        Rule::Node(NodeRule::EnumMember) => enumeration::named(state, inner),
        Rule::Node(NodeRule::EnumDeclaration) => enumeration::start(src, state, inner),
        Rule::Node(_)
        | Rule::Items(_)
        | Rule::Delimited(_)
        | Rule::Access(_)
        | Rule::Chain(_)
        | Rule::Terminator(_) => Step::Done(read_rule(src, state, request, rule)),
    }
}

fn enter_types(
    src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    inner: Request,
    rule: Rule,
) -> Step {
    match rule {
        Rule::Node(NodeRule::FunctionType) => callable::function(state, inner),
        Rule::Node(NodeRule::ConditionalType) => conditional_type::start(state, inner),
        Rule::Node(NodeRule::Type) => conditional_type::entry(src, inner),
        Rule::Node(NodeRule::TypeOperator) => type_operator::start(src, state, inner),
        Rule::Node(NodeRule::JsdocQuestionType) => type_doc::start(src, state, inner, true),
        Rule::Node(NodeRule::JsdocNonNullableType) => type_doc::start(src, state, inner, false),
        Rule::Delimited(DelimitedRule::IndexParameters) => {
            comma::index_parameters(src, state, inner)
        }
        Rule::Node(NodeRule::IndexSignature) => index_signature::start(src, state, inner),
        Rule::Node(NodeRule::CallSignature) => signature::start(src, state, inner),
        Rule::Node(NodeRule::StaticBlock) => class_special::block(src, state, inner),
        Rule::Node(NodeRule::ConstructorDeclaration) => {
            class_special::constructor(src, state, inner)
        }
        Rule::Node(NodeRule::PropertyDeclaration) => class_field::start(state, inner),
        Rule::Node(NodeRule::ClassDeclaration) => class_definition::declaration(src, state, inner),
        Rule::Node(NodeRule::ClassExpression) => class_definition::expression(src, state, inner),
        Rule::Delimited(DelimitedRule::ClassBody) => class_body::start(src, state, inner),
        Rule::Node(NodeRule::ClassElement) => class_element::start(inner),
        Rule::Node(NodeRule::GetAccessor) => object_entry::accessor(src, state, inner, true),
        Rule::Node(NodeRule::SetAccessor) => object_entry::accessor(src, state, inner, false),
        Rule::Node(NodeRule::MethodDeclaration) => object_entry::method(src, state, inner),
        Rule::Node(NodeRule::AccessorSignature) => accessor_signature::start(src, state, inner),
        Rule::Node(NodeRule::FunctionDeclaration) => functions::start(src, state, inner, false),
        Rule::Node(NodeRule::FunctionExpression) => functions::start(src, state, inner, true),
        Rule::Node(NodeRule::ConstructorType) => callable::construct(src, state, inner),
        Rule::Node(NodeRule::IntersectionType) => {
            type_series::start(src, state, inner, type_series::Level::Intersection)
        }
        Rule::Node(NodeRule::UnionType) => {
            type_series::start(src, state, inner, type_series::Level::Union)
        }
        Rule::Node(NodeRule::HeritageElement) => heritage::element(src, state, inner),
        Rule::Node(NodeRule::HeritageClause) => heritage_clause::start(src, state, inner),
        Rule::Node(NodeRule::InferType) => infer::start(src, state, inner),
        Rule::Node(NodeRule::ConciseBody) => concise::start(src, state.mode, inner),
        Rule::Node(NodeRule::SignatureReturn) => returns::signature(src, state, inner),
        Rule::Node(NodeRule::ReturnAnnotation) => returns::annotation(src, state.mode, inner),
        Rule::Node(NodeRule::YieldExpression) => yield_expression::start(src, state, inner),
        Rule::Node(NodeRule::Initializer) => initializer(src, state, inner),
        Rule::Node(NodeRule::Annotation) => annotation::start(src, state, inner),
        Rule::Node(NodeRule::Parameter) => groups::start(state, inner),
        Rule::Node(NodeRule::ThisParameter) => this_parameter::start(src, state, inner),
        Rule::Node(NodeRule::TypeOrPredicate) => predicate::start(src, state, inner),
        Rule::Node(NodeRule::AssertClause) => module_attributes::assertion(src, state, inner),
        Rule::Node(NodeRule::ModuleAttributes) => module_attributes::start(src, state, inner),
        Rule::Node(NodeRule::ModuleSpecifier) => module_attributes::specifier(src, state, inner),
        Rule::Node(NodeRule::ExportAssignment) => export_value::start(src, state, inner, true),
        Rule::Node(NodeRule::ExportDefault) => export_value::start(src, state, inner, false),
        Rule::Node(NodeRule::ExternalModuleReference) => external::start(src, state, inner),
        Rule::Node(NodeRule::ModuleReference) => module_path::start(inner),
        Rule::Node(NodeRule::ImportEqualsDeclaration) => import_equals::start(src, state, inner),
        Rule::Node(NodeRule::ImportDeclaration) => module_import::start(src, state, inner),
        Rule::Node(NodeRule::ExportDeclaration) => module_export::start(src, state, inner),
        Rule::Node(NodeRule::AttributeEntry) => attribute_entry::start(src, state, inner),
        Rule::Node(NodeRule::ImportAttributes) => import_attributes::start(src, state, inner),
        Rule::Node(NodeRule::ImportTypeAttributes) => import_options::start(src, state, inner),
        Rule::Node(NodeRule::ImportTypeBody) => import_body::start(src, state, inner),
        Rule::Node(NodeRule::ImportType) => import_type::start(inner),
        Rule::Node(NodeRule::TypePredicate) => type_predicate::simple(src, state, inner),
        Rule::Node(NodeRule::AssertsPredicate) => type_predicate::assertion(src, state, inner),
        Rule::Node(NodeRule::AssignmentExpression) => Step::Call(
            Rule::Node(NodeRule::YieldExpression),
            inner,
            Frame::AfterYield(inner),
        ),
        Rule::Node(_)
        | Rule::Items(_)
        | Rule::Delimited(_)
        | Rule::Access(_)
        | Rule::Chain(_)
        | Rule::Terminator(_) => enter_statements(src, state, request, inner, rule),
    }
}

fn enter(src: Input<'_, '_>, state: &mut Parser, request: Request, rule: Rule) -> Step {
    if request.depth == 0 {
        return failed(ParseError::Exhausted);
    }
    let inner = Request {
        depth: request.depth - 1,
        ..request
    };
    match rule {
        Rule::Node(NodeRule::Multiplicative) => binary::start(state, inner, Level::Multiplicative),
        Rule::Node(NodeRule::Additive) => binary::start(state, inner, Level::Additive),
        Rule::Node(NodeRule::Shift) => binary::start(state, inner, Level::Shift),
        Rule::Node(NodeRule::Relational) => binary::start(state, inner, Level::Relational),
        Rule::Node(NodeRule::Equality) => binary::start(state, inner, Level::Equality),
        Rule::Node(NodeRule::BitwiseAnd) => binary::start(state, inner, Level::BitwiseAnd),
        Rule::Node(NodeRule::BitwiseXor) => binary::start(state, inner, Level::BitwiseXor),
        Rule::Node(NodeRule::BitwiseOr) => binary::start(state, inner, Level::BitwiseOr),
        Rule::Node(NodeRule::LogicalAnd) => binary::start(state, inner, Level::LogicalAnd),
        Rule::Node(NodeRule::LogicalOr) => binary::start(state, inner, Level::LogicalOr),
        Rule::Node(NodeRule::ConditionalExpression) => conditional::start(state, inner),
        Rule::Node(NodeRule::Expression) => binary::start(state, inner, Level::Expression),
        Rule::Node(NodeRule::ExponentiationExpression) => power::start(src, state, inner),
        Rule::Node(NodeRule::UnaryExpression) => unary::start(src, state, inner),
        Rule::Node(NodeRule::TypeAssertion) => unary::assertion(src, state, inner),
        Rule::Node(NodeRule::AwaitExpression) => unary::await_start(src, state, inner),
        Rule::Node(NodeRule::UpdateExpression) => unary::update(src, state, inner),
        Rule::Node(NodeRule::NewExpression) => constructor::start(src, state, inner),
        Rule::Node(NodeRule::PostfixType) => type_postfix::start(state, inner),
        Rule::Node(NodeRule::MappedType) => mapped::start(src, state, inner),
        Rule::Node(NodeRule::MappedTypeParameter) => mapped_parameter::start(src, state, inner),
        Rule::Node(NodeRule::Remap) => mapped_parameter::remap(src, state, inner),
        Rule::Node(NodeRule::MemberExpression) => {
            member::start(state, inner, member::Owner::Member)
        }
        Rule::Node(NodeRule::LeftHandSide) => member::start(state, inner, member::Owner::Left),
        Rule::Chain(ChainRule::OptionalChain) => chain::start(src, state, inner),
        Rule::Access(AccessRule::OptionalSuffix) => optional::start(state, inner),
        Rule::Node(NodeRule::SpreadElement) => {
            array::spread(src, state, inner, array::SpreadForm::Element)
        }
        Rule::Node(NodeRule::Property) => {
            array::spread(src, state, inner, array::SpreadForm::Property)
        }
        Rule::Node(NodeRule::Argument) => array::argument(inner),
        Rule::Node(NodeRule::ArrayElement) => array::element(src, state, inner),
        Rule::Items(ItemsRule::ArrayElements) => array::elements(state, inner),
        Rule::Items(ItemsRule::PropertyList) => comma::properties(src, state, inner),
        Rule::Delimited(DelimitedRule::Arguments) => comma::arguments(src, state, inner),
        Rule::Delimited(DelimitedRule::ParameterList) => parameter_probe::start(src, state, inner),
        Rule::Delimited(DelimitedRule::TypeParameters) => comma::type_parameters(src, state, inner),
        Rule::Node(NodeRule::TypeParameter) => type_parameter::start(src, state, inner),
        Rule::Delimited(DelimitedRule::GenericArrowHead) => {
            generic_arrow_head::start(src, state.mode, inner)
        }
        Rule::Delimited(DelimitedRule::ParenthesizedHead) => comma::parenthesized(inner),
        Rule::Node(NodeRule::TypeArgument) => angle::argument(src, state.mode, inner),
        Rule::Delimited(DelimitedRule::TypeArguments) => {
            angle::start(src, state, inner, angle::Site::Type)
        }
        Rule::Delimited(DelimitedRule::TypeArgumentsInExpression) => {
            angle::start(src, state, inner, angle::Site::Expression)
        }
        Rule::Node(NodeRule::ArrayLiteral) => array::literal(src, state, inner, array::Form::Array),
        Rule::Node(NodeRule::TupleType) => {
            compound::start(src, state, inner, compound::Form::Tuple)
        }
        Rule::Node(NodeRule::TypeMember) => type_member::start(inner),
        Rule::Node(NodeRule::TypeLiteral) => {
            compound::start(src, state, inner, compound::Form::Literal)
        }
        Rule::Node(NodeRule::ObjectLiteral) => {
            array::literal(src, state, inner, array::Form::Object)
        }
        Rule::Node(NodeRule::ArrayBindingPattern) => array_binding::start(src, state, inner),
        Rule::Node(NodeRule::ObjectBindingPattern) => object_binding::start(src, state, inner),
        Rule::Node(NodeRule::BindingElement) => binding_element::start(src, state, inner),
        Rule::Node(NodeRule::BindingProperty) => binding_property::start(state, inner),
        Rule::Node(NodeRule::PropertyName) => key::property_name(src, state, inner),
        Rule::Node(NodeRule::ComputedName) => key::bracket(src, state, inner, key::Form::Computed),
        Rule::Node(NodeRule::ElementAccess) => key::bracket(src, state, inner, key::Form::Element),
        Rule::Node(NodeRule::PrimaryExpression) => atom::start(src, state, inner),
        Rule::Node(NodeRule::NamedSignature) => named_signature::start(state, inner),
        Rule::Node(NodeRule::ParenthesizedType) => type_group::start(src, state, inner),
        Rule::Node(NodeRule::PrimaryType) => type_primary::start(inner),
        Rule::Node(NodeRule::JsdocFunctionType) => jsdoc::start(src, state, inner),
        Rule::Node(NodeRule::JsdocParameter) => jsdoc_parameters::parameter(src, state, inner),
        Rule::Node(NodeRule::JsdocParameterType) => jsdoc_type::start(state, inner),
        Rule::Delimited(DelimitedRule::JsdocParameters) => {
            jsdoc_parameters::parameters(src, state, inner)
        }
        Rule::Node(NodeRule::TypeReference) => type_reference::start(src, state, inner),
        Rule::Node(NodeRule::TypeQuery) => type_query::start(src, state, inner),
        Rule::Node(_) | Rule::Items(_) | Rule::Delimited(_) | Rule::Terminator(_) => {
            enter_secondary(src, state, request, inner, rule)
        }
    }
}

fn resume_cut(state: &mut Parser, saved: usize, pos: usize, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => failed(ParseError::SyntaxError { offset: pos }),
        Err(StageError::Pending(target)) => pending(state, saved, target),
        other => Step::Done(other),
    }
}

fn initializer_value(
    src: Input<'_, '_>,
    state: &mut Parser,
    saved: usize,
    pos: usize,
    reply: Reply,
) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => missing_expression(src, state, pos),
        Err(StageError::Pending(target)) => pending(state, saved, target),
        other => Step::Done(other),
    }
}

fn after_yield(child: Request, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => Step::Call(
            Rule::Node(NodeRule::ArrowFunction),
            child,
            Frame::AfterArrow(child),
        ),
        other => Step::Done(other),
    }
}

fn after_arrow(state: &Parser, child: Request, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => assignment::fallback(state, child),
        other => Step::Done(other),
    }
}

fn after_spread_choice(inner: Request, reply: Reply) -> Step {
    match reply {
        Err(StageError::Parse(ParseError::Miss)) => Step::Call(
            Rule::Node(NodeRule::AssignmentExpression),
            inner,
            Frame::Forward,
        ),
        other => Step::Done(other),
    }
}

fn resume_class(src: Input<'_, '_>, state: &mut Parser, frame: ClassFrame, reply: Reply) -> Step {
    match frame {
        ClassFrame::Empty(q) => class_element::after_empty(state, q, reply),
        ClassFrame::Member(q, front, phase) => {
            class_element::after_body(state, q, front, phase, reply)
        }
        ClassFrame::Static(head) => class_special::after_block(state, &head, reply),
        ClassFrame::Body(head) => class_body::after_member(src, state, head, reply),
        ClassFrame::Definition(phase) => class_definition::resume(src, state, phase, reply),
        ClassFrame::FieldName(saved, q) => class_field::after_name(src, state, saved, q, reply),
        ClassFrame::Field(head, phase) => class_field::after_field(src, state, head, phase, reply),
    }
}

fn resume_signature(
    src: Input<'_, '_>,
    state: &mut Parser,
    frame: SignatureFrame,
    reply: Reply,
) -> Step {
    match frame {
        SignatureFrame::Named(phase) => named_signature::resume(src, state, phase, reply),
        SignatureFrame::IndexParameters(lead) => {
            index_signature::after_parameters(state, lead, reply)
        }
        SignatureFrame::IndexAnnotation(tail) => {
            index_signature::after_annotation(src, state, tail, reply)
        }
        SignatureFrame::Candidate(q, which) => {
            object_entry::after_member(src, state, q, &which, reply)
        }
        SignatureFrame::ObjectName(lead) => object_function::resume(src, state, lead, reply),
        SignatureFrame::FieldKey(lead, short) => {
            object_data::after_key(src, state, lead, short, reply)
        }
        SignatureFrame::FieldValue(head) => object_data::after_value(state, head, reply),
        SignatureFrame::Accessor(phase) => accessor_signature::resume(src, state, phase, reply),
        SignatureFrame::FunctionName(name) => functions::resume(state, name, reply),
        SignatureFrame::Function(phase) => function_signature::resume(src, state, phase, reply),
        SignatureFrame::TypeMembers(head) => type_members::after_item(src, state, head, reply),
        SignatureFrame::Signature(phase) => signature::resume(src, state, phase, reply),
        SignatureFrame::MemberSignature(q) => type_member::after_signature(src, state, q, reply),
        SignatureFrame::MemberBody(q, front, phase) => {
            type_member::after_body(state, q, front, phase, reply)
        }
    }
}

fn resume_type(src: Input<'_, '_>, state: &mut Parser, frame: TypeFrame, reply: Reply) -> Step {
    match frame {
        TypeFrame::Alias(phase) => type_alias::resume(src, state, phase, reply),
        TypeFrame::Heritage(phase) => heritage::resume(src, state, phase, reply),
        TypeFrame::Interface(phase) => interface::resume(src, state, phase, reply),
        TypeFrame::DocParameter(lead) => jsdoc_parameters::after_typed(state, lead, reply),
        TypeFrame::DocList(head) => jsdoc_parameters::after_item(src, state, head, reply),
        TypeFrame::DocPath(head) => jsdoc_type::after_path(src, state, head, reply),
        TypeFrame::DocTyped(head, dots) => jsdoc_type::after_operand(src, state, head, dots, reply),
        TypeFrame::DocSignature(lead) => jsdoc::after_parameters(src, state, lead, reply),
        TypeFrame::DocResult(lead, items, stop) => {
            jsdoc::after_result(state, lead, items, stop, reply)
        }
        TypeFrame::TypeLiteral(saved, left, context) => {
            compound::members(src, state, (saved, left), context, reply)
        }
        TypeFrame::Enumeration(phase) => enumeration::resume(src, state, phase, reply),
        TypeFrame::TypeBound(x) => type_parameter::finish(src, state, x, reply),
        TypeFrame::ParameterType(head, phase, pos) => {
            type_parameter::finish_type(src, state, head, &(phase, pos), reply)
        }
        TypeFrame::TupleOptional => tuple::after_optional(src, state, reply),
        TypeFrame::TupleOperand(head) => tuple::after_operand(state, head, reply),
        TypeFrame::TupleItem(head) => compound::after_item(src, state, head, reply),
        TypeFrame::ImportPlain(q) => import_type::after_plain(src, state, q, reply),
        TypeFrame::ImportOf(saved, start, context) => {
            import_type::after_of(state, saved, start, context, reply)
        }
        TypeFrame::ImportOperand(lead) => import_body::after_operand(state, lead, reply),
        TypeFrame::ImportOptions(lead, arg) => {
            import_body::after_options(src, state, lead, arg, reply)
        }
        TypeFrame::ImportArguments(head, name) => {
            import_tail::after_arguments(state, head, name, reply)
        }
        TypeFrame::Options(saved, pos, probe) => {
            import_options::finish(src, state, saved, (pos, probe), reply)
        }
        TypeFrame::Attribute(head) => attribute_entry::finish(src, state, head, reply),
        TypeFrame::Attached(head) => type_reference::after_arguments(state, head, reply),
        TypeFrame::Check(saved, q) => conditional_type::after_check(src, state, saved, q, reply),
        TypeFrame::Conditional(head, phase) => {
            conditional_type::resume(src, state, head, phase, reply)
        }
        TypeFrame::MemberPreview(prefix, saved) => {
            member::after_preview(state, prefix, saved, reply)
        }
        TypeFrame::MemberStrict(prefix, saved) => member::after_strict(state, prefix, saved, reply),
        TypeFrame::Angle(site, head) => angle::after_item(src, state, site, head, reply),
        TypeFrame::Group(head) => type_group::finish(src, state, &head, reply),
        TypeFrame::MappedConstraint(head) => mapped_parameter::finish(state, &head, reply),
        TypeFrame::MappedKey(lead, pos) => mapped::after_parameter(state, lead, pos, reply),
        TypeFrame::MappedName(key, pos) => mapped_body::after_name(src, state, key, pos, reply),
        TypeFrame::MappedAnnotation(body, pos) => {
            mapped_body::after_annotation(src, state, body, pos, reply)
        }
        TypeFrame::MappedMembers(tail) => mapped_body::after_members(src, state, &tail, reply),
        TypeFrame::PrimaryReference(q) => type_fallback::after_function(src, state, q, reply),
        TypeFrame::AbsentName(head) => type_fallback::after_name(src, state, head, reply),
        TypeFrame::AbsentArgs(head) => type_fallback::after_arguments(src, state, head, reply),
        TypeFrame::Keyword(q) => type_primary::after_keyword(src, state.mode, q, reply),
        TypeFrame::DocOperand(head, retry) => type_doc::after_operand(state, head, retry, reply),
        TypeFrame::Predicate(head, pos) => type_predicate::after_type(state, head, pos, reply),
        TypeFrame::Postfix(head) => type_postfix::after_head(src, state, head, reply),
        TypeFrame::Series(head, phase) => type_series::resume(src, state, head, phase, reply),
        TypeFrame::Operand(head) => type_operator::after_operand(state, head, reply),
        TypeFrame::Infer(head, phase) => infer::resume(src, state, head, phase, reply),
        TypeFrame::Index(prefix, pos) => type_postfix::after_index(src, state, prefix, pos, reply),
    }
}

fn resume_parameter(
    src: Input<'_, '_>,
    state: &mut Parser,
    frame: ParameterFrame,
    reply: Reply,
) -> Step {
    match frame {
        ParameterFrame::ParameterProbe(k, head) => {
            parameter_probe::resume(src, state, k, head, reply)
        }
        ParameterFrame::ParameterThis(q, front) => parameter::after_this(state, q, front, reply),
        ParameterFrame::ParameterRest(q, front) => {
            parameter_binding::after_rest(src, state, q, front, reply)
        }
        ParameterFrame::ParameterName(head) => {
            parameter_binding::after_name(src, state, head, reply)
        }
        ParameterFrame::ParameterPrivate(head) => {
            parameter_binding::after_private(src, state, head, reply)
        }
        ParameterFrame::ParameterAnnotation(head) => {
            parameter_binding::after_annotation(state, head, reply)
        }
        ParameterFrame::ParameterDefault(head, ty) => {
            parameter_binding::finish(state, head, ty, reply)
        }
        ParameterFrame::ThisType(head) => this_parameter::finish(state, &head, reply),
    }
}

fn resume_statement(
    src: Input<'_, '_>,
    state: &mut Parser,
    frame: StatementFrame,
    reply: Reply,
) -> Step {
    match frame {
        StatementFrame::AfterExport(q) => declaration::after_export(src, state, q, reply),
        StatementFrame::Declaration(head, part) => declaration::resume(state, head, part, reply),
        StatementFrame::Jump(lead) => jump_value::resume(src, state, lead, reply),
        StatementFrame::Expression(q) => expression_statement::resume(src, state, q, reply),
        StatementFrame::Branch(lead, phase) => branch::resume(src, state, lead, phase, reply),
        StatementFrame::Label(q, saved) => scoped::after_label(src, state, q, saved, reply),
        StatementFrame::WithTest(lead) => scoped::after_test(src, state, lead, reply),
        StatementFrame::ScopedBody(lead, id, flag) => {
            scoped::finish(src, state, lead, (id, flag), reply)
        }
        StatementFrame::Loop(lead, phase) => loops::resume(src, state, lead, phase, reply),
        StatementFrame::ForBinding(q) => for_binding::finish(state, q, reply),
        StatementFrame::For(lead, phase) => for_loop::resume(src, state, lead, phase, reply),
        StatementFrame::Block(head) => block::after_list(src, state, head, reply),
        StatementFrame::List(head) => statements::after_item(state, head, reply),
        StatementFrame::Control(lead, phase) => control::resume(src, state, lead, phase, reply),
        StatementFrame::Clause(lead, test) => switch::after_list(src, state, lead, test, reply),
        StatementFrame::CaseList(head, fallback) => {
            case_list::after_item(src, state, head, fallback, reply)
        }
        StatementFrame::VariableName(saved, q) => variable::after_name(state, saved, q, reply),
        StatementFrame::VariableStatement(q) => variable_statement::finish(src, state, q, reply),
        StatementFrame::DeclaratorField(head, phase) => {
            variable::after_field(state, head, phase, reply)
        }
    }
}

fn resume_member(src: Input<'_, '_>, state: &mut Parser, frame: MemberFrame, reply: Reply) -> Step {
    match frame {
        MemberFrame::Head(head, choice) => member::after_head(src, state, head, choice, reply),
        MemberFrame::Call(prefix) => member::after_call(src, state, prefix, reply),
        MemberFrame::Property(p, pos) => member::after_property(src, state, p, pos, reply),
        MemberFrame::Element(prefix) => member::after_element(src, state, prefix, reply),
        MemberFrame::Tag(prefix) => member::after_tag(src, state, prefix, reply),
        MemberFrame::Angle(prefix) => member::after_angle(src, state, prefix, reply),
        MemberFrame::Chain(prefix) => member::after_chain(src, state, prefix, reply),
    }
}

fn resume_module(src: Input<'_, '_>, state: &mut Parser, frame: ModuleFrame, reply: Reply) -> Step {
    match frame {
        ModuleFrame::Source(head, pos) => module_source::after_source(src, state, head, pos, reply),
        ModuleFrame::Attributes(source) => module_source::after_attrs(src, state, source, reply),
        ModuleFrame::ImportEquals(target) => import_equals::resume(src, state, target, reply),
        ModuleFrame::Reference(q) => module_path::resume(src, state, q, reply),
        ModuleFrame::External(lead, pos) => external::resume(src, state, lead, pos, reply),
        ModuleFrame::Block(head) => module_block::after_list(src, state, head, reply),
        ModuleFrame::Segment(head) => named_space::segment(src, state, head, reply),
        ModuleFrame::Named(head) => named_space::after_block(state, &head, reply),
        ModuleFrame::Ambient(lead) => ambient::resume(src, state, lead, reply),
        ModuleFrame::ExportValue(lead, equals, pos) => {
            export_value::resume(src, state, lead, (equals, pos), reply)
        }
    }
}

fn resume_binding(
    src: Input<'_, '_>,
    state: &mut Parser,
    frame: BindingFrame,
    reply: Reply,
) -> Step {
    match frame {
        BindingFrame::ArrayBinding(head) => {
            array_binding::after_element(src, state, head, reply, Owner::Binding)
        }
        BindingFrame::ObjectBinding(head) => {
            object_binding::after_property(src, state, head, reply)
        }
        BindingFrame::BindingRest(q, saved) => binding_element::after_rest(q, saved, reply),
        BindingFrame::BindingName(q, saved, dots) => {
            binding_element::after_name(state, q, saved, dots, reply)
        }
        BindingFrame::BindingInit(head) => binding_element::finish(state, &head, reply),
        BindingFrame::PropertyRest(q, saved) => {
            binding_property::after_rest(state, q, saved, reply)
        }
        BindingFrame::Shorthand(head, dots) => {
            binding_property::shorthand(src, state, head, dots, reply)
        }
        BindingFrame::PropertyKey(head) => binding_property::key(src, state, head, reply),
        BindingFrame::PropertyTarget(head, key, pos) => {
            binding_property::target(state, &head, key, pos, reply)
        }
    }
}

fn resume_binary(src: Input<'_, '_>, state: &mut Parser, frame: BinaryFrame, reply: Reply) -> Step {
    match frame {
        BinaryFrame::First(head) => binary::first(src, state, head, reply),
        BinaryFrame::Right(prefix) => binary::right(src, state, prefix, reply, false),
        BinaryFrame::Assertion(cast) => binary::cast(src, state, cast, reply),
        BinaryFrame::AfterType(prefix) => binary::right(src, state, prefix, reply, true),
    }
}

fn resume(src: Input<'_, '_>, state: &mut Parser, frame: Frame, reply: Reply) -> Step {
    match frame {
        Frame::Bindings(kind) => resume_binding(src, state, kind, reply),
        Frame::Classes(kind) => resume_class(src, state, *kind, reply),
        Frame::Parameters(kind) => resume_parameter(src, state, *kind, reply),
        Frame::Jsx(kind) => resume_jsx(src, state, *kind, reply),
        Frame::Signatures(kind) => resume_signature(src, state, *kind, reply),
        Frame::Modules(kind) => resume_module(src, state, kind, reply),
        Frame::Types(kind) => resume_type(src, state, *kind, reply),
        Frame::Statements(kind) => resume_statement(src, state, kind, reply),
        Frame::Forward => Step::Done(reply),
        Frame::Cut(saved, pos) => resume_cut(state, saved, pos, reply),
        Frame::ArrowBody(head) => arrow::finish(src, state, &head, reply),
        Frame::ParenArrow(p) => paren_arrow::resume(src, state, *p, reply),
        Frame::Callable(p) => callable::resume(src, state, *p, reply),
        Frame::Decorator(head) => decorator::finish(src, state, &head, reply),
        Frame::GroupFirst(head) => groups::first(src, state, *head, reply),
        Frame::GroupTrailing(middle) => groups::trailing(src, state, *middle, reply),
        Frame::Retry(q, next) => match reply {
            Err(StageError::Parse(ParseError::Miss)) => retry(q, next),
            other => Step::Done(other),
        },
        Frame::Binary(kind) => resume_binary(src, state, kind, reply),
        Frame::ConditionalTest(saved, inner) => {
            conditional::after_test(src, state, saved, inner, reply)
        }
        Frame::ConditionalTrue(head) => conditional::after_true(src, state, &head, reply),
        Frame::ConditionalFalse(head) => conditional::after_false(state, &head, reply),
        Frame::PowerBase(base) => power::after_base(src, state, &base, reply),
        Frame::PowerRight(head) => power::right(state, &head, reply),
        Frame::UnaryOperand(head) => unary::finish(state, &head, reply),
        Frame::AssertionType(a) => unary::asserted_type(src, state, &a, reply),
        Frame::AssertionOperand(a, ty) => unary::asserted_operand(src, state, &a, ty, reply),
        Frame::UpdateOperand(ctx) => unary::postfix(src, state, ctx, reply),
        Frame::Members(kind) => resume_member(src, state, kind, reply),
        Frame::ChainStart(q, saved, question) => {
            chain::after_first(state, q, saved, question, reply)
        }
        Frame::Optional(work, branch) => optional::resume(src, state, *work, branch, reply),
        Frame::ConstructorMember(head) => constructor::after_member(src, state, head, reply),
        Frame::ConstructorArguments(head, ctor) => {
            constructor::after_arguments(state, head, ctor, reply)
        }
        Frame::ArrayElements(head) => {
            array_binding::after_element(src, state, head, reply, Owner::Elements)
        }
        Frame::ArrayLiteral(head) => array::after_elements(src, state, head, reply),
        Frame::Decorators(head) => decorators::after_item(state, head, reply),
        Frame::Comma(owner, head) => comma::after_item(src, state, owner, head, reply),
        Frame::SpreadOperand(head) => array::after_spread(state, head, reply),
        Frame::AfterSpread(inner) => after_spread_choice(inner, reply),
        Frame::Bracket(head) => key::finish(src, state, &head, reply),
        Frame::Group(head) => atom::finish(src, state, &head, reply),
        Frame::TemplateChild(flavor, context) => {
            template::after_child(src, state, flavor, context, reply)
        }
        Frame::TemplateSpans(flavor, head, spans) => {
            template::after_span(state, flavor, head, spans, reply)
        }
        Frame::YieldOperand(head) => yield_expression::finish(state, head, reply),
        Frame::AfterYield(child) => after_yield(child, reply),
        Frame::AfterArrow(child) => after_arrow(state, child, reply),
        Frame::AssignmentHead(saved, inner) => assignment::after_head(state, saved, inner, reply),
        Frame::AssignmentOperator(head) => assignment::after_operator(state, &head, reply),
        Frame::InitializerValue(saved, pos) => initializer_value(src, state, saved, pos, reply),
    }
}

fn ahead<'a, 'b>(src: Input<'a, '_>, tokens: &'b Tokens, pos: usize) -> Input<'a, 'b> {
    Input {
        src: src.src,
        entry: src.entry,
        ahead: Some(tokens.at(pos)),
        javascript: src.javascript,
    }
}

fn resume_lookahead(pos: usize, frame: &Frame, reply: &Reply) -> usize {
    let Frame::Binary(_) = frame else {
        return pos;
    };
    let Ok(value) = reply else {
        return pos;
    };
    match cursor::unpack(value) {
        Some(item) => item.stop,
        None => pos,
    }
}

pub(super) fn probe_incremental_input(
    mut src: Input<'_, '_>,
    state: &mut Parser,
    request: Request,
    rule: Rule,
) -> Reply {
    let mode = state.mode;
    let mut stack = Stack {
        slots: Vec::new(),
        live: 0,
    };
    let mut seen = Memory::new(src.src.len());
    let mut tokens = Tokens::new(src.src, mode);
    let mut pos = request.pos;
    tokens.load(src.src, pos, mode);
    let mut step = enter(ahead(src, &tokens, pos), state, request, rule);
    loop {
        match step {
            Step::Call(target, child, frame) => {
                let attempt = seen.attempt(src, state, target, child);
                let known = match &attempt {
                    Some(attempt) => seen.knows(attempt),
                    None => false,
                };
                if known {
                    let missed = Err(StageError::Parse(ParseError::Miss));
                    tokens.load(src.src, pos, mode);
                    step = resume(ahead(src, &tokens, pos), state, frame, missed);
                } else {
                    stack.push((frame, src.entry, attempt, pos));
                    pos = child.pos;
                    tokens.load(src.src, pos, mode);
                    step = enter(ahead(src, &tokens, pos), state, child, target);
                }
            }
            Step::Doc(target, child, frame, at) => {
                stack.push((frame, src.entry, None, pos));
                if src.entry.is_none() {
                    src.entry = Some(at);
                }
                pos = child.pos;
                tokens.load(src.src, pos, mode);
                step = enter(ahead(src, &tokens, pos), state, child, target);
            }
            Step::Done(reply) => {
                let Some((frame, previous, attempt, at)) = stack.pop() else {
                    return reply;
                };
                src.entry = previous;
                pos = at;
                seen.settle(attempt, state.node_count(), &reply);
                let look = resume_lookahead(pos, &frame, &reply);
                tokens.load(src.src, look, mode);
                step = resume(ahead(src, &tokens, look), state, frame, reply);
            }
        }
    }
}

#[cfg(test)]
fn enter_plain(src: &[u8], state: &mut Parser, request: Request, rule: Rule) -> Step {
    enter(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
        rule,
    )
}

#[cfg(test)]
fn resume_plain(src: &[u8], state: &mut Parser, frame: Frame, reply: Reply) -> Step {
    resume(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        frame,
        reply,
    )
}

pub fn probe_incremental(src: &[u8], state: &mut Parser, request: Request, rule: Rule) -> Reply {
    probe_incremental_input(
        Input {
            src,
            entry: None,
            ahead: None,
            javascript: None,
        },
        state,
        request,
        rule,
    )
}

#[cfg(test)]
fn check_declaration(src: &[u8], mode: crate::Mode, request: Request, rule: Rule) {
    let mut complete = Parser::empty(mode);
    let deep = Request {
        depth: request.depth.max(64),
        ..request
    };
    assert!(
        probe_incremental(src, &mut complete, deep, rule).is_ok(),
        "expected the enclosing rule to finish on {src:?}"
    );
    assert!(
        (0..complete.log.checkpoint()).any(|i| complete
            .log
            .token(i)
            .is_some_and(|t| t.kind == TokenKind::KwClass)),
        "expected a committed class in {src:?}"
    );
}

#[cfg(test)]
fn suspend_declaration(src: &[u8], state: &mut Parser, request: Request, rule: Rule) -> Reply {
    check_declaration(src, state.mode, request, rule);
    let mut src = Input {
        src,
        entry: None,
        ahead: None,
        javascript: None,
    };
    let mut frames = Vec::new();
    let mut step = enter(src, state, request, rule);
    loop {
        step = match step {
            Step::Call(target, child, frame) => {
                frames.push((frame, src.entry));
                if child.depth > 0 && matches!(target, Rule::Node(NodeRule::ExportedDeclaration)) {
                    Step::Done(Err(StageError::Pending(target)))
                } else {
                    enter(src, state, child, target)
                }
            }
            Step::Doc(target, child, frame, at) => {
                frames.push((frame, src.entry));
                if src.entry.is_none() {
                    src.entry = Some(at);
                }
                enter(src, state, child, target)
            }
            Step::Done(reply) => match frames.pop() {
                Some((frame, previous)) => {
                    src.entry = previous;
                    resume(src, state, frame, reply)
                }
                None => return reply,
            },
        };
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Frame, Next, Stack, Step, enter_plain as enter, probe_incremental, resume_plain as resume,
        suspend_declaration,
    };
    use crate::full::javascript::SourceType;
    use crate::full::{Context, Kind, Parser, Request, StageError, Value};
    use crate::{LexError, Mode, NodeRule, ParseError, Rule, TokenKind};
    use alloc::vec::Vec;
    use core::mem::discriminant;

    fn request(depth: usize) -> Request {
        Request {
            pos: 0,
            depth,
            context: Context::root(),
        }
    }

    #[test]
    fn lookahead_and_jsdoc_preserve_source_type() {
        let src = b"x";
        let mut tokens = super::Tokens::new(src, Mode::Tsx);
        tokens.load(src, 0, Mode::Tsx);
        for javascript in [None, Some(SourceType::Script), Some(SourceType::Module)] {
            let input = super::Input {
                src,
                entry: None,
                ahead: None,
                javascript,
            };
            let cached = super::ahead(input, &tokens, 0);
            let entered = cached.with_entry(0).with_entry(1);
            assert_eq!(entered.entry, Some(0));
            for value in [cached, entered, super::ahead(entered, &tokens, 0)] {
                assert!(matches!(
                    (javascript, value.javascript),
                    (None, None)
                        | (Some(SourceType::Script), Some(SourceType::Script))
                        | (Some(SourceType::Module), Some(SourceType::Module))
                ));
            }
        }
    }

    fn check_active_array(mode: Mode) {
        let src = b"p\n* [\n* x\n* ,\n* y\n* ]";
        let array = Rule::Node(NodeRule::ArrayBindingPattern);
        let q = Request {
            pos: 1,
            ..request(4)
        };
        let active = super::Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let mut state = Parser::empty(mode);
        assert!(matches!(
            probe_incremental(src, &mut state, q, array),
            Err(StageError::Parse(ParseError::Miss))
        ));
        let at_entry = super::Input {
            src,
            entry: Some(1),
            ahead: None,
            javascript: None,
        };
        assert!(matches!(
            super::probe_incremental_input(at_entry, &mut state, q, array),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
        let Ok(Value::Node(node)) = super::probe_incremental_input(active, &mut state, q, array)
        else {
            panic!("expected an array binding")
        };
        assert_eq!((node.span.start, node.span.stop), (4, src.len()));
        let Kind::ArrayBindingPattern(items) = &state.node(node.id).unwrap().kind else {
            panic!("expected binding elements")
        };
        assert_eq!(items.values.len(), 2);
        assert_eq!(state.log.checkpoint(), 5);
        let kinds = [
            TokenKind::LeftBracket,
            TokenKind::Identifier,
            TokenKind::Comma,
            TokenKind::Identifier,
            TokenKind::RightBracket,
        ];
        for (i, kind) in kinds.into_iter().enumerate() {
            let item = state.log.token(i).unwrap();
            assert!(item.kind == kind && item.preceding_line_break());
        }
        let mut short = Parser::empty(mode);
        let shallow = Request { depth: 3, ..q };
        assert!(matches!(
            super::probe_incremental_input(active, &mut short, shallow, array),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
    }

    #[test]
    fn active_input_reaches_children_and_resumed_list_separators() {
        check_active_array(Mode::Ts);
        check_active_array(Mode::Tsx);
    }

    #[test]
    fn failed_active_arrow_restores_the_prefix_before_grouping() {
        let src = b"p\n* (\n* x\n* )";
        let active = super::Input {
            src,
            entry: Some(0),
            ahead: None,
            javascript: None,
        };
        let name = Rule::Node(NodeRule::IdentifierReference);
        let arrow = Rule::Node(NodeRule::ArrowFunction);
        let assign = Rule::Node(NodeRule::AssignmentExpression);
        let q = Request {
            pos: 1,
            ..request(64)
        };
        let mut state = Parser::empty(Mode::Tsx);
        assert!(probe_incremental(src, &mut state, request(1), name).is_ok());
        assert!(matches!(
            super::probe_incremental_input(active, &mut state, q, arrow),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert_eq!(state.log.token(0).unwrap().span.stop, 1);
        assert!(state.log.token(1).is_none());
        let Ok(Value::Node(group)) = super::probe_incremental_input(active, &mut state, q, assign)
        else {
            panic!("expected a grouped expression")
        };
        assert_eq!((group.span.start, group.span.stop), (4, src.len()));
        assert!(matches!(
            state.node(group.id).unwrap().kind,
            Kind::ParenthesizedExpression(_)
        ));
        assert_eq!(state.log.checkpoint(), 4);
        for i in 1..4 {
            assert!(state.log.token(i).unwrap().preceding_line_break());
        }
    }

    #[test]
    fn only_binary_lookahead_follows_the_consumed_cursor() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" x + y";
        let binding = Rule::Node(NodeRule::BindingName);
        let Ok(Value::Node(name)) = probe_incremental(src, &mut state, request(2), binding) else {
            panic!("expected an identifier")
        };
        let Step::Call(_, _, frame) =
            super::binary::start(&state, request(8), super::binary::Level::Additive)
        else {
            panic!("expected a binary operand")
        };
        let miss = Err(StageError::Parse(ParseError::Miss));
        assert_eq!(super::resume_lookahead(0, &frame, &miss), 0);
        let node = Ok(Value::Node(name));
        assert_eq!(super::resume_lookahead(0, &frame, &node), 2);
        let advanced = Ok(Value::At(name, 3));
        assert_eq!(super::resume_lookahead(0, &frame, &advanced), 3);
        assert_eq!(super::resume_lookahead(1, &Frame::Forward, &advanced), 1);
    }

    #[test]
    fn first_choices_reuse_the_child_nodes_and_token_spans() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b" x ;";
        let binding = Rule::Node(NodeRule::BindingName);
        let Ok(Value::Node(name)) = probe_incremental(src, &mut state, request(2), binding) else {
            panic!("expected a binding identifier")
        };
        assert_eq!((name.span.start, name.span.stop), (1, 2));
        assert!(matches!(
            state.node(name.id).unwrap().kind,
            Kind::Identifier
        ));
        let q = Request {
            pos: name.span.stop,
            ..request(2)
        };
        let statement = Rule::Node(NodeRule::Statement);
        let Ok(Value::Node(empty)) = probe_incremental(src, &mut state, q, statement) else {
            panic!("expected an empty statement")
        };
        assert_eq!((empty.span.start, empty.span.stop), (3, 4));
        assert!(matches!(
            state.node(empty.id).unwrap().kind,
            Kind::EmptyStatement
        ));
        assert_eq!(state.log.checkpoint(), 2);
    }

    #[test]
    fn choices_spend_depth_before_scanning_and_propagate_lexical_errors() {
        for rule in [NodeRule::BindingName, NodeRule::Statement] {
            let rule = Rule::Node(rule);
            let mut state = Parser::empty(Mode::Tsx);
            for depth in 0..2 {
                assert!(matches!(
                    probe_incremental(b" /*", &mut state, request(depth), rule),
                    Err(StageError::Parse(ParseError::Exhausted))
                ));
            }
            assert!(matches!(
                probe_incremental(b" /*", &mut state, request(2), rule),
                Err(StageError::Parse(ParseError::Lexical(
                    LexError::UnterminatedComment { offset: 3 }
                )))
            ));
            assert_eq!(state.log.checkpoint(), 0);
        }
    }

    #[test]
    fn computed_binding_names_and_defaults_finish_without_speculative_tokens() {
        let rule = Rule::Node(NodeRule::BindingName);
        for (text, tokens) in [
            ("{[k]:v}", 7),
            ("{k:v=a}", 7),
            ("{x,[k]:v}", 9),
            ("[x,,...{[k]:x}]", 13),
            ("[x, {k:v=y}]", 11),
            ("[x,,y=v]", 8),
        ] {
            let src = text.as_bytes();
            let mut state = Parser::empty(Mode::Tsx);
            let Ok(Value::Node(name)) = probe_incremental(src, &mut state, request(32), rule)
            else {
                panic!("expected a complete binding pattern")
            };
            assert_eq!((name.span.start, name.span.stop), (0, src.len()));
            assert_eq!(state.log.checkpoint(), tokens);
            assert_eq!(state.log.token(tokens - 1).unwrap().span.stop, src.len());
        }
    }

    #[test]
    fn first_pending_choice_preserves_the_live_prefix() {
        for (src, owner, pending) in [
            (
                "x {[k=>{class C{}}]:v}",
                NodeRule::BindingName,
                NodeRule::ExportedDeclaration,
            ),
            (
                "x class C{}",
                NodeRule::Statement,
                NodeRule::ExportedDeclaration,
            ),
        ] {
            let mut state = Parser::empty(Mode::Tsx);
            let src = src.as_bytes();
            let first = Rule::Node(NodeRule::BindingIdentifier);
            assert!(probe_incremental(src, &mut state, request(1), first).is_ok());
            let q = Request {
                pos: 1,
                ..request(32)
            };
            let result = suspend_declaration(src, &mut state, q, Rule::Node(owner));
            let Err(StageError::Pending(Rule::Node(target))) = result else {
                panic!("expected the first pending alternative")
            };
            assert_eq!(discriminant(&target), discriminant(&pending));
            assert_eq!(state.log.checkpoint(), 1);
            assert!(matches!(
                state.log.token(0).unwrap().kind,
                TokenKind::Identifier
            ));
            assert!(state.log.token(1).is_none());
        }
    }

    fn assert_choice_order(owner: NodeRule, alternatives: &[NodeRule]) {
        let mut state = Parser::empty(Mode::Ts);
        let mut q = request(4);
        q.pos = 1;
        q.context.ambient = true;
        let mut step = enter(b" ", &mut state, q, Rule::Node(owner));
        for expected in alternatives {
            let Step::Call(Rule::Node(target), child, frame) = step else {
                panic!("expected another alternative")
            };
            assert_eq!(discriminant(&target), discriminant(expected));
            assert_eq!((child.pos, child.depth), (1, 3));
            assert!(child.context.ambient);
            let miss = StageError::Parse(ParseError::Miss);
            step = resume(b" ", &mut state, frame, Err(miss));
        }
        assert!(matches!(
            step,
            Step::Done(Err(StageError::Parse(ParseError::Miss)))
        ));
    }

    #[test]
    fn consecutive_misses_visit_every_alternative_at_the_same_depth() {
        assert_choice_order(
            NodeRule::PropertyName,
            &[
                NodeRule::ComputedName,
                NodeRule::PrivateName,
                NodeRule::PropertyIdentifier,
            ],
        );
        assert_choice_order(
            NodeRule::BindingName,
            &[
                NodeRule::BindingIdentifier,
                NodeRule::ArrayBindingPattern,
                NodeRule::ObjectBindingPattern,
            ],
        );
        assert_choice_order(
            NodeRule::Statement,
            &[
                NodeRule::EmptyStatement,
                NodeRule::Block,
                NodeRule::VariableStatement,
                NodeRule::Declaration,
                NodeRule::IfStatement,
                NodeRule::LabelledStatement,
                NodeRule::BreakStatement,
                NodeRule::ContinueStatement,
                NodeRule::ReturnStatement,
                NodeRule::ThrowStatement,
                NodeRule::WithStatement,
                NodeRule::DebuggerStatement,
                NodeRule::IterationStatement,
                NodeRule::SwitchStatement,
                NodeRule::TryStatement,
                NodeRule::ExpressionStatement,
            ],
        );
    }

    #[test]
    fn aliases_forward_the_only_or_last_alternative() {
        assert_choice_order(NodeRule::FunctionBody, &[NodeRule::Block]);
        assert_choice_order(NodeRule::AutoAccessor, &[NodeRule::PropertyDeclaration]);
        assert_choice_order(
            NodeRule::IterationStatement,
            &[
                NodeRule::WhileStatement,
                NodeRule::DoStatement,
                NodeRule::ForStatement,
            ],
        );
        assert_choice_order(
            NodeRule::ModuleDeclaration,
            &[
                NodeRule::NamespaceBody,
                NodeRule::AmbientModule,
                NodeRule::GlobalAugmentation,
            ],
        );
        assert_choice_order(
            NodeRule::TupleElementType,
            &[NodeRule::RestType, NodeRule::OptionalType],
        );
    }

    #[test]
    fn raw_file_forwards_the_statement_list_without_consuming_eof() {
        let file = Rule::Items(crate::ItemsRule::File);
        for mode in [Mode::Ts, Mode::Tsx] {
            let mut s = Parser::empty(mode);
            assert!(matches!(
                probe_incremental(b"/*", &mut s, request(1), file),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
            assert_eq!(s.log.checkpoint(), 0);
            let Ok(Value::Items(items)) = probe_incremental(b"; }", &mut s, request(64), file)
            else {
                panic!("expected the raw prefix before the closing brace")
            };
            assert_eq!((items.span.start, items.span.stop), (0, 1));
            assert_eq!(items.values.len(), 1);
            assert_eq!(s.log.checkpoint(), 1);
            assert!(matches!(s.log.token(0).unwrap().kind, TokenKind::Semicolon));
            let mut s = Parser::empty(mode);
            let Ok(Value::Items(empty)) = probe_incremental(b"  ", &mut s, request(64), file)
            else {
                panic!("expected empty source elements")
            };
            assert!(empty.values.is_empty());
            assert_eq!((empty.span.start, empty.span.stop), (0, 0));
            assert_eq!(s.log.checkpoint(), 0);
        }
    }

    #[test]
    fn committed_failures_do_not_retry() {
        let mut state = Parser::empty(Mode::Ts);
        let frame = Frame::Retry(request(2), Next::StatementBlock);
        let syntax = StageError::Parse(ParseError::SyntaxError { offset: 7 });
        assert!(matches!(
            resume(b"", &mut state, frame, Err(syntax)),
            Step::Done(Err(StageError::Parse(ParseError::SyntaxError {
                offset: 7
            })))
        ));
        let frame = Frame::Retry(request(2), Next::StatementBlock);
        let limit = StageError::Parse(ParseError::TooLarge);
        assert!(matches!(
            resume(b"", &mut state, frame, Err(limit)),
            Step::Done(Err(StageError::Parse(ParseError::TooLarge)))
        ));
    }

    #[test]
    fn initializer_forwards_the_assignment_value_without_the_leading_equal() {
        let src = b" = y = z";
        let mut state = Parser::empty(Mode::Tsx);
        let init = Rule::Node(NodeRule::Initializer);
        let mut q = request(64);
        q.context.allow_arrow_return = false;
        let Ok(Value::Node(value)) = probe_incremental(src, &mut state, q, init) else {
            panic!("expected an initializer")
        };
        assert!(state.node(value.id).unwrap().context.allow_arrow_return);
        assert_eq!((value.span.start, value.span.stop), (3, src.len()));
        assert!(matches!(
            state.node(value.id).unwrap().kind,
            Kind::BinaryExpression(..)
        ));
        assert_eq!(state.log.checkpoint(), 4);
        assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::Equal));
    }

    fn failed_initializer(src: &[u8]) -> StageError {
        let mut state = Parser::empty(Mode::Tsx);
        let init = Rule::Node(NodeRule::Initializer);
        let Err(issue) = probe_incremental(src, &mut state, request(64), init) else {
            panic!("expected an initializer error")
        };
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(state.log.token(0).unwrap().kind, TokenKind::Equal));
        issue
    }

    #[test]
    fn initializer_miss_skips_trivia_except_at_eof() {
        for (text, expected) in [(" = /*π*/ ;", 10), (" =  ]", 4), (" = // tail", 2)] {
            assert!(matches!(
                failed_initializer(text.as_bytes()),
                StageError::Parse(ParseError::SyntaxError { offset }) if offset == expected
            ));
        }
        assert!(matches!(
            failed_initializer(b" = /*"),
            StageError::Parse(ParseError::Lexical(LexError::UnterminatedComment {
                offset: 5
            }))
        ));
    }

    #[test]
    fn pending_through_the_initializer_cut_restores_a_nonempty_prefix() {
        let mut state = Parser::empty(Mode::Ts);
        let src = b"x = y=>{class C{}}";
        let leaf = Rule::Node(NodeRule::BindingIdentifier);
        assert!(matches!(
            probe_incremental(src, &mut state, request(1), leaf),
            Ok(Value::Node(_))
        ));
        let init = Rule::Node(NodeRule::Initializer);
        let q = Request {
            pos: 1,
            ..request(16)
        };
        assert!(matches!(
            suspend_declaration(src, &mut state, q, init),
            Err(StageError::Pending(Rule::Node(
                NodeRule::ExportedDeclaration
            )))
        ));
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            state.log.token(0).unwrap().kind,
            TokenKind::Identifier
        ));
        assert!(state.log.token(1).is_none());
    }

    #[test]
    fn depth_zero_takes_priority_at_each_entry() {
        let init = Rule::Node(NodeRule::Initializer);
        for depth in 0..3 {
            let mut state = Parser::empty(Mode::Tsx);
            assert!(matches!(
                probe_incremental(b"= /*", &mut state, request(depth), init),
                Err(StageError::Parse(ParseError::Exhausted))
            ));
        }
        let mut state = Parser::empty(Mode::Ts);
        assert!(matches!(
            probe_incremental(b"/*", &mut state, request(0), init),
            Err(StageError::Parse(ParseError::Exhausted))
        ));
        assert!(matches!(
            probe_incremental(b"x", &mut state, request(1), init),
            Err(StageError::Parse(ParseError::Miss))
        ));
        assert_eq!(state.log.checkpoint(), 0);
    }

    #[test]
    fn type_probe_peeks_before_spending_child_depth() {
        let mut state = Parser::empty(Mode::Tsx);
        let init = Rule::Node(NodeRule::Initializer);
        let mut q = request(1);
        q.context.type_probe = true;
        q.context.allow_arrow_return = false;
        let Ok(Value::Node(name)) = probe_incremental(b" =  ]", &mut state, q, init) else {
            panic!("expected a missing identifier in the type probe")
        };
        assert_eq!((name.span.start, name.span.stop), (2, 2));
        assert!(state.node(name.id).unwrap().context.allow_arrow_return);
        assert_eq!(state.log.checkpoint(), 1);
        assert!(matches!(
            probe_incremental(b"= /*", &mut state, q, init),
            Err(StageError::Parse(ParseError::Lexical(
                LexError::UnterminatedComment { .. }
            )))
        ));
    }

    #[test]
    fn popping_and_retrying_reuses_the_top_slot() {
        let mut stack = Stack {
            slots: Vec::new(),
            live: 0,
        };
        stack.push((Frame::InitializerValue(5, 0), None, None, 3));
        stack.push((Frame::AfterYield(request(2)), Some(7), None, 4));
        assert!(matches!(
            stack.pop(),
            Some((Frame::AfterYield(_), Some(7), None, 4))
        ));
        assert!(matches!(
            stack.slots.get(1),
            Some((Frame::Forward, None, None, 0))
        ));
        stack.push((Frame::Forward, Some(11), None, 9));
        assert_eq!(stack.slots.len(), 2);
        assert!(matches!(
            stack.pop(),
            Some((Frame::Forward, Some(11), None, 9))
        ));
        assert!(matches!(
            stack.pop(),
            Some((Frame::InitializerValue(5, 0), None, None, 3))
        ));
        assert!(stack.pop().is_none());
    }
}
