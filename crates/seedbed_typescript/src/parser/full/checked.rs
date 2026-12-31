use super::check_stack::{
    Cursor, Edge, Handle, Issue, Limit, Progress, Siblings, Stack, View, earlier, walk,
};
use super::check_view::Header;
use super::{FileError, FileKind, SourceFile, check_view, parse_source_file};
use crate::check::accessor_check::check_accessor_check;
use crate::check::ambient_check::check_ambient_check;
use crate::check::ambient_module_check::check_ambient_module_check;
use crate::check::angle_list::check_angle_list;
use crate::check::attribute_check::check_attribute_check;
use crate::check::check_enum_member_check;
use crate::check::class_member_check::check_class_member_check;
use crate::check::class_private::check_class_private;
use crate::check::constructor_check::plan::check_constructor_check;
use crate::check::decorator_check::check_decorator_check;
use crate::check::dialect::{Angle, check_angle_check, check_jsx_check};
pub use crate::check::directives::Hits as DirectiveHits;
use crate::check::directives::check_directives;
use crate::check::dynamic_name::check_dynamic_name;
pub use crate::check::field_check::Hits as FieldHits;
use crate::check::field_check::check_fields;
pub use crate::check::flow::{Control, Labels, Returns};
use crate::check::flow::{check_control_flow, check_labels, check_switch, check_throw};
use crate::check::form_check::check_form_check;
use crate::check::generator_check::check_generator_check;
use crate::check::generic_parameter::check_generic_parameter;
use crate::check::heritage_check::check_heritage_check;
use crate::check::import_argument::check_import_argument;
use crate::check::import_clause_check::check_import_clause_check;
use crate::check::index::check_index_check;
use crate::check::jsdoc_type_check::check_jsdoc_type_check;
pub use crate::check::jump::Slots as JumpSlots;
use crate::check::loop_head::check_loop_head;
pub use crate::check::loop_head::{Declarations as LoopDeclarations, Hits as LoopHead, Waiting};
use crate::check::member_modifier::check_member_modifier;
pub use crate::check::meta::Hits as MetaHits;
use crate::check::meta::check_meta_check;
use crate::check::method_check::check_method_check;
use crate::check::modifier_check::check_modifier_check;
use crate::check::module_placement::check_module_placement;
use crate::check::namespace_check::check_namespace_check;
pub use crate::check::object_check::Hits as ObjectHits;
use crate::check::object_check::check_objects;
pub use crate::check::operator::Slots as OperatorSlots;
use crate::check::operator::check_operator_check;
use crate::check::overload_check::{check_overload_check, recall};
use crate::check::parameter_check::check_parameter_check;
use crate::check::parameter_property::check_parameter_property;
pub use crate::check::pattern::{RestHits, SpreadHits};
use crate::check::pattern::{check_rest_pattern, check_spread_pattern};
use crate::check::predicate_check::check_predicate_check;
pub use crate::check::private_check::Hits as PrivateHits;
use crate::check::private_check::check_private_check;
use crate::check::receiver_check::check_receiver_check;
pub use crate::check::reference::Slots as LoopTarget;
use crate::check::reference::check_loop_target;
use crate::check::regex::check_regex;
use crate::check::reserved_type_name::check_reserved_type_name;
pub use crate::check::strict_names::Hits as StrictHits;
use crate::check::strict_names::check_strict_names;
pub use crate::check::super_check::Hits as SuperHits;
use crate::check::super_check::check_super_check;
pub use crate::check::suspension::{AwaitHits, DefaultHits};
use crate::check::suspension::{check_await_check, check_parameter_default, check_yield_check};
pub use crate::check::tuple::Hits as TupleHits;
use crate::check::tuple::check_tuple_check;
use crate::check::type_context::check_type_context;
use crate::check::type_operator_check::check_type_operator_check;
pub use crate::check::variable_binding::Hits as BindingHits;
use crate::check::variable_binding::check_variable_binding;
pub use crate::check::variable_context::Hits as ResourceHits;
use crate::check::variable_context::check_variable_context;
pub use crate::check::variable_list::Hits as ListHits;
use crate::check::variable_list::check_variable_list;
use crate::text::Span;
use alloc::vec::Vec;

pub const DIRECTIVE_PARAMETER: usize = 0;
pub const DIRECTIVE_STATEMENT: usize = 1;
pub const STRICT_RESERVED: usize = 2;
pub const STRICT_CONTEXTUAL: usize = 3;
pub const STRICT_RESTRICTED: usize = 4;
pub const STRICT_WITH: usize = 5;
pub const STRICT_DELETE: usize = 6;
pub const STRICT_LABEL: usize = 7;
pub const UNBOUND_BREAK: usize = 8;
pub const UNBOUND_CONTINUE: usize = 9;
pub const CROSS_FUNCTION: usize = 10;
pub const DUPLICATE_LABEL: usize = 11;
pub const BREAK_TARGET: usize = 12;
pub const CONTINUE_TARGET: usize = 13;
pub const DUPLICATE_DEFAULT: usize = 14;
pub const THROW_LINE_BREAK: usize = 15;
pub const RETURN_OUTSIDE: usize = 16;
pub const STATIC_RETURN: usize = 17;
pub const SETTER_VALUE: usize = 18;
use crate::check::write::{check_assignment_target, check_update_target};
pub const LOOP_MULTIPLE: usize = 19;
pub const LOOP_INITIALIZER: usize = 20;
pub const LOOP_ANNOTATION: usize = 21;
pub const LOOP_ASYNC: usize = 22;
pub const LOOP_AWAIT: usize = 23;
pub const LOOP_STATIC: usize = 24;
pub const LOOP_DESTRUCTURED: usize = 25;
pub const ASSIGNMENT_INVALID: usize = 26;
pub const ASSIGNMENT_OPTIONAL: usize = 27;
pub const UPDATE_INVALID: usize = 28;
pub const UPDATE_OPTIONAL: usize = 29;
pub const LOOP_INVALID: usize = 30;
pub const LOOP_OPTIONAL: usize = 31;
pub const OPERATOR_COALESCING: usize = 32;
pub const OPERATOR_OPTIONAL_TAG: usize = 33;
pub const OPERATOR_DELETE_OPERAND: usize = 34;
pub const OPERATOR_DELETE_PRIVATE: usize = 35;
pub const META_WRONG: usize = 36;
pub const META_DEFER: usize = 37;
pub const META_NEW_TARGET: usize = 38;
pub const PRIVATE_RESERVED: usize = 39;
pub const PRIVATE_OUTSIDE: usize = 40;
pub const PRIVATE_MISPLACED: usize = 41;
pub const SUPER_COMPUTED: usize = 42;
pub const SUPER_CALL: usize = 43;
pub const SUPER_MEMBER: usize = 44;
pub const SUPER_BASE: usize = 45;
pub const REST_LAST: usize = 46;
pub const REST_COMMA: usize = 47;
pub const REST_RENAMED: usize = 48;
pub const REST_INITIALIZER: usize = 49;
pub const SPREAD_LAST_ARRAY: usize = 50;
pub const SPREAD_LAST_OBJECT: usize = 51;
pub const SPREAD_INITIALIZER: usize = 52;
pub const SPREAD_NESTED: usize = 53;
pub const SPREAD_TARGET: usize = 54;
pub const SPREAD_OPTIONAL: usize = 55;
pub const OBJECT_COVER: usize = 56;
pub const OBJECT_OPTIONAL: usize = 61;
pub const OBJECT_DEFINITE: usize = 62;
pub const OBJECT_PRIVATE: usize = 63;
pub const OBJECT_BIGINT: usize = 64;
pub const OBJECT_COMMA: usize = 65;
pub const VARIABLE_UNBLOCKED: usize = 66;
pub const RESOURCE_MODIFIERS: usize = 67;
pub const AWAIT_USING: usize = 68;
pub const STATIC_RESOURCE: usize = 69;
pub const AWAIT_CONTEXT: usize = 86;
pub const AWAIT_STATIC: usize = 87;
pub const AWAIT_SCRIPT: usize = 88;
pub const YIELD_CONTEXT: usize = 89;
pub const DEFAULT_AWAIT: usize = 90;
pub const DEFAULT_YIELD: usize = 91;
pub const FIELD_ABSTRACT: usize = 131;
pub const TUPLE_REQUIRED: usize = 187;
pub const TUPLE_REPEATED_REST: usize = 188;
pub const TUPLE_OPTIONAL_AFTER_REST: usize = 189;
pub const TUPLE_OPTIONAL_REST: usize = 190;
pub const TUPLE_TRAILING_OPTIONAL: usize = 191;
pub const TUPLE_MISPLACED_REST: usize = 192;
pub const VARIABLE_EMPTY: usize = 312;
pub const VARIABLE_TRAILING: usize = 313;
pub const RESOURCE_IN: usize = 314;
pub const RESOURCE_AMBIENT: usize = 315;
pub const RESOURCE_CASE: usize = 316;
pub const BINDING_MISSING: usize = 317;
pub const BINDING_DESTRUCTURING: usize = 318;
pub const BINDING_RESOURCE: usize = 319;
pub const DEFINITE_INITIALIZER: usize = 320;
pub const DEFINITE_TYPE: usize = 321;
pub const DEFINITE_CONTEXT: usize = 322;
pub const BINDING_LET: usize = 323;
pub const ENUM_MEMBER_PRIVATE_NAME: usize = 328;
pub const JSX_REPEATED_NAME: usize = 329;
pub const JSX_EMPTY_ATTRIBUTE: usize = 330;
pub const JSX_COMMA_EXPRESSION: usize = 331;
pub const ANGLE_ASSERTION: usize = 332;
pub const ANGLE_ARROW: usize = 333;

pub struct Pair {
    pub first: Option<Issue>,
    pub second: Option<Issue>,
}

pub struct Abrupt {
    pub duplicate: Option<Span>,
    pub line: Option<Span>,
    pub control: Control,
    pub labels: Labels,
}

pub struct Members {
    pub modifiers: Option<Issue>,
    pub member_modifier: Option<Issue>,
    pub class_member: Option<Issue>,
}

pub struct Leaves {
    pub jsdoc: Option<Issue>,
    pub dialect: Option<Issue>,
    pub dynamic_name: Option<Issue>,
    pub form: Option<Issue>,
    pub regex: Option<Issue>,
}

pub struct Candidates {
    pub directives: DirectiveHits,
    pub names: StrictHits,
    pub abrupt: Abrupt,
    pub loop_head: LoopHead,
    pub assignment_target: LoopTarget,
    pub update_target: LoopTarget,
    pub loop_target: LoopTarget,
    pub operators: OperatorSlots,
    pub meta: MetaHits,
    pub private_use: PrivateHits,
    pub super_use: SuperHits,
    pub rest: RestHits,
    pub spread: SpreadHits,
    pub objects: ObjectHits,
    pub resources: ResourceHits,
    pub parameters: Option<Issue>,
    pub receiver: Option<Issue>,
    pub property: Option<Issue>,
    pub waits: AwaitHits,
    pub yields: Option<Span>,
    pub defaults: DefaultHits,
    pub accessor: Option<Issue>,
    pub ctor: Option<Issue>,
    pub method: Option<Issue>,
    pub generator: Option<Issue>,
    pub heritage: Option<Issue>,
    pub class_private: Option<Issue>,
    pub fields: FieldHits,
    pub decorator: Option<Issue>,
    pub members: Members,
    pub overload: Option<Issue>,
    pub generic_parameter: Option<Issue>,
    pub reserved_name: Option<Issue>,
    pub angles: Option<Issue>,
    pub tuples: TupleHits,
    pub type_context: Option<Issue>,
    pub predicate: Option<Issue>,
    pub indices: Pair,
    pub type_operator: Option<Issue>,
    pub placement: Option<Issue>,
    pub ambient: Option<Issue>,
    pub ambient_module: Option<Issue>,
    pub namespaces: Option<Issue>,
    pub import_clause: Option<Issue>,
    pub import_argument: Option<Issue>,
    pub attributes: Option<Issue>,
    pub variables: ListHits,
    pub binding: BindingHits,
    pub leaves: Leaves,
}

pub struct Suite<'a> {
    src: &'a [u8],
    file: &'a SourceFile,
}

impl<'a> Suite<'a> {
    #[must_use]
    pub fn new(src: &'a [u8], file: &'a SourceFile) -> Self {
        Self { src, file }
    }

    #[must_use]
    pub fn survey(
        &self,
        node: Handle,
        path: &Stack,
        memo: Vec<Siblings>,
    ) -> (Option<Candidates>, Vec<Siblings>) {
        match check_view::header(self.file, node) {
            Some(info) => {
                let memo = recall(self.src, self.file, &info, path, memo);
                let entry = latest(&memo, path.depth());
                (Some(self.candidates(node, &info, path, entry)), memo)
            }
            None => (None, memo),
        }
    }

    fn candidates(
        &self,
        node: Handle,
        info: &Header,
        path: &Stack,
        entry: Option<&Siblings>,
    ) -> Candidates {
        let directives = check_directives(self.src, self.file, node, info, path);
        let names = check_strict_names(self.src, self.file, node, info, path);
        let abrupt = abrupt_candidates(self.src, self.file, node, info, path);
        let loop_head = check_loop_head(self.src, self.file, node, info, path);
        let assignment_target = check_assignment_target(self.src, self.file, node, path);
        let update_target = check_update_target(self.src, self.file, node, info);
        let loop_target = check_loop_target(self.src, self.file, node, info);
        let operators = check_operator_check(self.src, self.file, node, info, path);
        let meta = check_meta_check(self.src, self.file, node, info, path);
        let private_use = check_private_check(self.src, self.file, node, info, path);
        let super_use = check_super_check(self.file, node, info, path);
        let rest = check_rest_pattern(self.src, self.file, node, info, path);
        let spread = check_spread_pattern(self.src, self.file, node, info, path);
        let objects = check_objects(self.src, self.file, node, info, path);
        let resources = check_variable_context(self.src, self.file, node, info, path);
        let parameters = check_parameter_check(self.src, self.file, node, info, path);
        let receiver = check_receiver_check(self.src, self.file, node, info, path);
        let property = check_parameter_property(self.src, self.file, node, info, path);
        let waits = check_await_check(self.src, self.file, node, info, path);
        let yields = check_yield_check(self.src, self.file, node, info);
        let defaults = check_parameter_default(self.src, self.file, node, info, path);
        let accessor = check_accessor_check(self.src, self.file, node, info, path);
        let ctor = check_constructor_check(self.file, node, info);
        let method = check_method_check(self.src, self.file, node, info, path);
        let generator = check_generator_check(self.file, node, info, path, method);
        let heritage = check_heritage_check(self.src, self.file, node, info, path);
        let class_private = check_class_private(self.src, self.file, node, info, path);
        let fields = check_fields(self.src, self.file, node, info, path);
        let decorator = check_decorator_check(self.src, self.file, node, info, path);
        let members = member_candidates(self.src, self.file, node, info, path);
        let overload = check_overload_check(self.src, self.file, node, path, entry);
        let generic_parameter = check_generic_parameter(self.src, self.file, node, info, path);
        let reserved_name = check_reserved_type_name(self.src, self.file, node, info, path);
        let angles = check_angle_list(self.src, self.file, node, info, path);
        let tuples = check_tuple_check(self.file, node, info);
        let type_context = check_type_context(self.src, self.file, node, info, path);
        let predicate = check_predicate_check(self.src, self.file, node, info, path);
        let indices = index_candidates(self.file, node, info, path);
        let type_operator = check_type_operator_check(self.src, self.file, node, info, path);
        let placement = check_module_placement(self.src, self.file, node, info, path);
        let ambient = check_ambient_check(self.src, self.file, node, info, path);
        let ambient_module = check_ambient_module_check(self.src, self.file, node, info, path);
        let namespaces = check_namespace_check(self.src, self.file, node, info, path);
        let import_clause = check_import_clause_check(self.src, self.file, node, info, path);
        let import_argument = check_import_argument(self.src, self.file, node, info, path);
        let attributes = check_attribute_check(self.src, self.file, node, info, path);
        let variables = check_variable_list(self.file, node, info, path);
        let binding = check_variable_binding(self.src, self.file, node, info, path);
        let leaves = leaf_candidates(self.src, self.file, node, info, path);
        Candidates {
            directives,
            names,
            abrupt,
            loop_head,
            assignment_target,
            update_target,
            loop_target,
            operators,
            meta,
            private_use,
            super_use,
            rest,
            spread,
            objects,
            resources,
            parameters,
            receiver,
            property,
            waits,
            yields,
            defaults,
            accessor,
            ctor,
            method,
            generator,
            heritage,
            class_private,
            fields,
            decorator,
            members,
            overload,
            generic_parameter,
            reserved_name,
            angles,
            tuples,
            type_context,
            predicate,
            indices,
            type_operator,
            placement,
            ambient,
            ambient_module,
            namespaces,
            import_clause,
            import_argument,
            attributes,
            variables,
            binding,
            leaves,
        }
    }
}

pub(super) fn record(best: Option<Issue>, priority: usize, result: Option<Span>) -> Option<Issue> {
    match result {
        Some(span) => earlier(best, Some(Issue { priority, span })),
        None => best,
    }
}

fn jsx(src: &[u8], file: &SourceFile, node: Handle, best: Option<Issue>) -> Option<Issue> {
    let hit = check_jsx_check(src, file, node);
    let best = record(best, JSX_REPEATED_NAME, hit.duplicate);
    let best = record(best, JSX_EMPTY_ATTRIBUTE, hit.empty);
    record(best, JSX_COMMA_EXPRESSION, hit.comma)
}

fn evaluate(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    best: Option<Issue>,
) -> Option<Issue> {
    let best = record(
        best,
        ENUM_MEMBER_PRIVATE_NAME,
        check_enum_member_check(file, node),
    );
    let best = jsx(src, file, node, best);
    let assertion = check_angle_check(file, node, info, Angle::Assertion);
    let best = record(best, ANGLE_ASSERTION, assertion);
    let arrow = check_angle_check(file, node, info, Angle::Arrow);
    record(best, ANGLE_ARROW, arrow)
}

fn pair(priority: usize, problem: Option<Issue>, separate: Option<Issue>) -> Pair {
    if let Some(issue) = problem
        && issue.priority < priority
    {
        return Pair {
            first: problem,
            second: separate,
        };
    }
    Pair {
        first: separate,
        second: problem,
    }
}

fn index_candidates(file: &SourceFile, node: Handle, info: &Header, path: &Stack) -> Pair {
    let result = check_index_check(file, node, info, path);
    pair(202, result.problem, result.comma)
}

fn abrupt_candidates(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Abrupt {
    let duplicate = check_switch(src, file, node, info);
    let line = check_throw(file, node, info);
    let control = check_control_flow(src, file, node, path);
    let labels = check_labels(src, file, node, path, &control);
    Abrupt {
        duplicate,
        line,
        control,
        labels,
    }
}

fn member_candidates(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Members {
    Members {
        modifiers: check_modifier_check(src, file, node, info, path),
        member_modifier: check_member_modifier(src, file, node, info, path),
        class_member: check_class_member_check(src, file, node, info, path),
    }
}

fn leaf_candidates(
    src: &[u8],
    file: &SourceFile,
    node: Handle,
    info: &Header,
    path: &Stack,
) -> Leaves {
    Leaves {
        jsdoc: check_jsdoc_type_check(src, file, node, info),
        dialect: evaluate(src, file, node, info, None),
        dynamic_name: check_dynamic_name(src, file, node, info, path),
        form: check_form_check(src, file, node, info, path),
        regex: check_regex(src, file, node, info),
    }
}

fn leaves(hits: &Leaves, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.jsdoc);
    let best = earlier(best, hits.dialect);
    let best = earlier(best, hits.dynamic_name);
    let best = earlier(best, hits.form);
    earlier(best, hits.regex)
}

fn openings(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, DIRECTIVE_PARAMETER, hits.directives.parameter);
    let best = record(best, DIRECTIVE_STATEMENT, hits.directives.statement);
    let best = record(best, STRICT_RESERVED, hits.names.reserved);
    let best = record(best, STRICT_CONTEXTUAL, hits.names.contextual);
    let best = record(best, STRICT_RESTRICTED, hits.names.restricted);
    let best = record(best, STRICT_WITH, hits.names.with_statement);
    let best = record(best, STRICT_DELETE, hits.names.delete_identifier);
    record(best, STRICT_LABEL, hits.names.labelled_declaration)
}

fn jumps(hits: &Abrupt, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, UNBOUND_BREAK, hits.control.jumps.unbound_break);
    let best = record(best, UNBOUND_CONTINUE, hits.control.jumps.unbound_continue);
    let best = record(best, CROSS_FUNCTION, hits.control.jumps.crossing);
    let best = record(best, DUPLICATE_LABEL, hits.labels.duplicate);
    let best = record(best, BREAK_TARGET, hits.labels.break_target);
    record(best, CONTINUE_TARGET, hits.labels.continue_target)
}

fn abrupt(hits: &Abrupt, best: Option<Issue>) -> Option<Issue> {
    let returns = &hits.control.returns;
    let best = record(best, DUPLICATE_DEFAULT, hits.duplicate);
    let best = record(best, THROW_LINE_BREAK, hits.line);
    let best = record(best, RETURN_OUTSIDE, returns.outside);
    let best = record(best, STATIC_RETURN, returns.in_static);
    record(best, SETTER_VALUE, returns.setter)
}

fn loop_heads(hits: &LoopHead, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, LOOP_MULTIPLE, hits.declarations.multiple);
    let best = record(best, LOOP_INITIALIZER, hits.declarations.initialized);
    let best = record(best, LOOP_ANNOTATION, hits.declarations.annotated);
    let best = record(best, LOOP_ASYNC, hits.async_name);
    let best = record(best, LOOP_AWAIT, hits.waiting.context);
    let best = record(best, LOOP_STATIC, hits.waiting.in_static);
    record(best, LOOP_DESTRUCTURED, hits.destructured)
}

fn writes(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, ASSIGNMENT_INVALID, hits.assignment_target.invalid);
    let best = record(best, ASSIGNMENT_OPTIONAL, hits.assignment_target.optional);
    let best = record(best, UPDATE_INVALID, hits.update_target.invalid);
    record(best, UPDATE_OPTIONAL, hits.update_target.optional)
}

fn loop_targets(hits: &LoopTarget, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, LOOP_INVALID, hits.invalid);
    record(best, LOOP_OPTIONAL, hits.optional)
}

fn operators(slots: &OperatorSlots, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, OPERATOR_COALESCING, slots.coalescing);
    let best = record(best, OPERATOR_OPTIONAL_TAG, slots.optional_tag);
    let best = record(best, OPERATOR_DELETE_OPERAND, slots.delete_operand);
    record(best, OPERATOR_DELETE_PRIVATE, slots.delete_private)
}

fn classes(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.heritage);
    let best = earlier(best, hits.class_private);
    let best = earlier(best, hits.fields.problem);
    let best = record(best, FIELD_ABSTRACT, hits.fields.initializer);
    earlier(best, hits.decorator)
}

fn members(hits: &Members, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.modifiers);
    let best = earlier(best, hits.member_modifier);
    earlier(best, hits.class_member)
}

fn modules(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.placement);
    let best = earlier(best, hits.ambient);
    let best = earlier(best, hits.ambient_module);
    let best = earlier(best, hits.namespaces);
    let best = earlier(best, hits.import_clause);
    let best = earlier(best, hits.import_argument);
    earlier(best, hits.attributes)
}

fn generics(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.generic_parameter);
    let best = earlier(best, hits.reserved_name);
    earlier(best, hits.angles)
}

fn tuples(hits: &TupleHits, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, TUPLE_REQUIRED, hits.required);
    let best = record(best, TUPLE_REPEATED_REST, hits.repeated);
    let best = record(best, TUPLE_OPTIONAL_AFTER_REST, hits.after_rest);
    let best = record(best, TUPLE_OPTIONAL_REST, hits.optional_rest);
    let best = record(best, TUPLE_TRAILING_OPTIONAL, hits.trailing);
    record(best, TUPLE_MISPLACED_REST, hits.misplaced)
}

fn type_positions(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.type_context);
    earlier(best, hits.predicate)
}

fn indices(hits: &Pair, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.first);
    earlier(best, hits.second)
}

fn contexts(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, META_WRONG, hits.meta.wrong);
    let best = record(best, META_DEFER, hits.meta.missing_call);
    let best = record(best, META_NEW_TARGET, hits.meta.new_target);
    let best = record(best, PRIVATE_RESERVED, hits.private_use.reserved);
    let best = record(best, PRIVATE_OUTSIDE, hits.private_use.outside);
    let best = record(best, PRIVATE_MISPLACED, hits.private_use.misplaced);
    let best = record(best, SUPER_COMPUTED, hits.super_use.computed);
    let best = record(best, SUPER_CALL, hits.super_use.call);
    let best = record(best, SUPER_MEMBER, hits.super_use.member);
    record(best, SUPER_BASE, hits.super_use.base)
}

fn patterns(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, REST_LAST, hits.rest.last);
    let best = record(best, REST_COMMA, hits.rest.comma);
    let best = record(best, REST_RENAMED, hits.rest.renamed);
    let best = record(best, REST_INITIALIZER, hits.rest.initializer);
    let best = record(best, SPREAD_LAST_ARRAY, hits.spread.last_array);
    let best = record(best, SPREAD_LAST_OBJECT, hits.spread.last_object);
    let best = record(best, SPREAD_INITIALIZER, hits.spread.initializer);
    let best = record(best, SPREAD_NESTED, hits.spread.nested);
    let best = record(best, SPREAD_TARGET, hits.spread.target);
    record(best, SPREAD_OPTIONAL, hits.spread.optional)
}

fn objects(hits: &ObjectHits, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, OBJECT_COVER, hits.cover);
    let best = earlier(best, hits.problem);
    let best = record(best, OBJECT_OPTIONAL, hits.optional);
    let best = record(best, OBJECT_DEFINITE, hits.definite);
    let best = record(best, OBJECT_PRIVATE, hits.private_name);
    let best = record(best, OBJECT_BIGINT, hits.bigint_name);
    record(best, OBJECT_COMMA, hits.computed_comma)
}

fn resources(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, VARIABLE_UNBLOCKED, hits.resources.unblocked);
    let best = record(best, RESOURCE_MODIFIERS, hits.resources.resource_modifiers);
    let best = record(best, AWAIT_USING, hits.resources.await_using);
    record(best, STATIC_RESOURCE, hits.resources.static_resource)
}

fn variables(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, VARIABLE_EMPTY, hits.variables.empty);
    let best = record(best, VARIABLE_TRAILING, hits.variables.trailing_comma);
    let best = record(best, RESOURCE_IN, hits.variables.resource_in);
    let best = record(best, RESOURCE_AMBIENT, hits.variables.ambient_resource);
    let best = record(best, RESOURCE_CASE, hits.variables.case_resource);
    let best = record(best, BINDING_MISSING, hits.binding.missing_initializer);
    let best = record(best, BINDING_DESTRUCTURING, hits.binding.destructuring);
    let best = record(best, BINDING_RESOURCE, hits.binding.resource_pattern);
    let best = record(
        best,
        DEFINITE_INITIALIZER,
        hits.binding.definite_initializer,
    );
    let best = record(best, DEFINITE_TYPE, hits.binding.definite_type);
    let best = record(best, DEFINITE_CONTEXT, hits.binding.definite_context);
    record(best, BINDING_LET, hits.binding.let_name)
}

fn suspensions(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = record(best, AWAIT_CONTEXT, hits.waits.context);
    let best = record(best, AWAIT_STATIC, hits.waits.in_static);
    let best = record(best, AWAIT_SCRIPT, hits.waits.script);
    let best = record(best, YIELD_CONTEXT, hits.yields);
    let best = record(best, DEFAULT_AWAIT, hits.defaults.awaits);
    record(best, DEFAULT_YIELD, hits.defaults.yields)
}

fn signatures(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.parameters);
    let best = earlier(best, hits.receiver);
    let best = earlier(best, hits.property);
    let best = suspensions(hits, best);
    earlier(best, hits.accessor)
}

fn methods(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = earlier(best, hits.ctor);
    let best = earlier(best, hits.method);
    earlier(best, hits.generator)
}

#[must_use]
pub fn merge_local(hits: &Candidates, best: Option<Issue>) -> Option<Issue> {
    let best = openings(hits, best);
    let best = jumps(&hits.abrupt, best);
    let best = abrupt(&hits.abrupt, best);
    let best = loop_heads(&hits.loop_head, best);
    let best = writes(hits, best);
    let best = loop_targets(&hits.loop_target, best);
    let best = operators(&hits.operators, best);
    let best = contexts(hits, best);
    let best = patterns(hits, best);
    let best = objects(&hits.objects, best);
    let best = resources(hits, best);
    let best = signatures(hits, best);
    let best = methods(hits, best);
    let best = classes(hits, best);
    let best = members(&hits.members, best);
    let best = earlier(best, hits.overload);
    let best = generics(hits, best);
    let best = tuples(&hits.tuples, best);
    let best = type_positions(hits, best);
    let best = indices(&hits.indices, best);
    let best = earlier(best, hits.type_operator);
    let best = modules(hits, best);
    let best = variables(hits, best);
    leaves(&hits.leaves, best)
}

impl View for Suite<'_> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        check_view::next(self.file, parent, cursor)
    }

    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {
        let (hits, memo) = self.survey(node, path, progress.memo);
        let best = match hits {
            Some(hits) => merge_local(&hits, progress.best),
            None => progress.best,
        };
        Progress { best, memo }
    }
}

fn latest(memo: &[Siblings], depth: usize) -> Option<&Siblings> {
    if depth > 0 && depth <= memo.len() {
        return Some(&memo[depth - 1]);
    }
    None
}

pub fn run(src: &[u8], file: &SourceFile, limit: usize) -> Result<Option<Issue>, Limit> {
    let suite = Suite::new(src, file);
    walk(&suite, limit)
}

pub enum Error {
    File(FileError),
    Capacity,
    Violation(Issue),
}

pub fn read(src: &[u8], kind: FileKind, depth: usize, limit: usize) -> Result<SourceFile, Error> {
    let file = match parse_source_file(src, kind, depth) {
        Ok(file) => file,
        Err(error) => return Err(Error::File(error)),
    };
    match run(src, &file, limit) {
        Ok(None) => Ok(file),
        Ok(Some(issue)) => Err(Error::Violation(issue)),
        Err(Limit::Capacity) => Err(Error::Capacity),
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/parser/full/checked_tests.rs"]
mod tests;
