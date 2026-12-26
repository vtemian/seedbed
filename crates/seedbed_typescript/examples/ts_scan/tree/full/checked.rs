use std::io;
use std::mem::discriminant;
use std::sync::{Mutex, PoisonError};

use seedbed_typescript::full;
use seedbed_typescript::full::check_stack::{
    Cursor, Edge, Handle, Issue, Progress, Stack, View, walk,
};
use seedbed_typescript::full::checked::{
    ANGLE_ARROW, ANGLE_ASSERTION, ASSIGNMENT_INVALID, ASSIGNMENT_OPTIONAL, AWAIT_CONTEXT,
    AWAIT_SCRIPT, AWAIT_STATIC, AWAIT_USING, BINDING_DESTRUCTURING, BINDING_LET, BINDING_MISSING,
    BINDING_RESOURCE, BREAK_TARGET, CONTINUE_TARGET, CROSS_FUNCTION, Candidates, DEFAULT_AWAIT,
    DEFAULT_YIELD, DEFINITE_CONTEXT, DEFINITE_INITIALIZER, DEFINITE_TYPE, DIRECTIVE_PARAMETER,
    DIRECTIVE_STATEMENT, DUPLICATE_DEFAULT, DUPLICATE_LABEL, ENUM_MEMBER_PRIVATE_NAME,
    FIELD_ABSTRACT, JSX_COMMA_EXPRESSION, JSX_EMPTY_ATTRIBUTE, JSX_REPEATED_NAME, LOOP_ANNOTATION,
    LOOP_ASYNC, LOOP_AWAIT, LOOP_DESTRUCTURED, LOOP_INITIALIZER, LOOP_INVALID, LOOP_MULTIPLE,
    LOOP_OPTIONAL, LOOP_STATIC, META_DEFER, META_NEW_TARGET, META_WRONG, OBJECT_BIGINT,
    OBJECT_COMMA, OBJECT_COVER, OBJECT_DEFINITE, OBJECT_OPTIONAL, OBJECT_PRIVATE,
    OPERATOR_COALESCING, OPERATOR_DELETE_OPERAND, OPERATOR_DELETE_PRIVATE, OPERATOR_OPTIONAL_TAG,
    PRIVATE_MISPLACED, PRIVATE_OUTSIDE, PRIVATE_RESERVED, RESOURCE_AMBIENT, RESOURCE_CASE,
    RESOURCE_IN, RESOURCE_MODIFIERS, REST_COMMA, REST_INITIALIZER, REST_LAST, REST_RENAMED,
    RETURN_OUTSIDE, SETTER_VALUE, SPREAD_INITIALIZER, SPREAD_LAST_ARRAY, SPREAD_LAST_OBJECT,
    SPREAD_NESTED, SPREAD_OPTIONAL, SPREAD_TARGET, STATIC_RESOURCE, STATIC_RETURN,
    STRICT_CONTEXTUAL, STRICT_DELETE, STRICT_LABEL, STRICT_RESERVED, STRICT_RESTRICTED,
    STRICT_WITH, SUPER_BASE, SUPER_CALL, SUPER_COMPUTED, SUPER_MEMBER, Suite, THROW_LINE_BREAK,
    TUPLE_MISPLACED_REST, TUPLE_OPTIONAL_AFTER_REST, TUPLE_OPTIONAL_REST, TUPLE_REPEATED_REST,
    TUPLE_REQUIRED, TUPLE_TRAILING_OPTIONAL, UNBOUND_BREAK, UNBOUND_CONTINUE, UPDATE_INVALID,
    UPDATE_OPTIONAL, VARIABLE_EMPTY, VARIABLE_TRAILING, VARIABLE_UNBLOCKED, YIELD_CONTEXT,
    merge_local,
};
use seedbed_typescript::{Mode, Span};

const CHECKS: [(&str, usize); 352] = [
    ("directives.non_simple_parameter", DIRECTIVE_PARAMETER),
    ("directives.directive_statement", DIRECTIVE_STATEMENT),
    ("strict_names.reserved", STRICT_RESERVED),
    ("strict_names.contextual", STRICT_CONTEXTUAL),
    ("strict_names.restricted", STRICT_RESTRICTED),
    ("strict_names.with_statement", STRICT_WITH),
    ("strict_names.delete_identifier", STRICT_DELETE),
    ("strict_names.labelled_declaration", STRICT_LABEL),
    ("control_flow.unbound_break", UNBOUND_BREAK),
    ("control_flow.unbound_continue", UNBOUND_CONTINUE),
    ("control_flow.cross_function", CROSS_FUNCTION),
    ("labels.duplicate", DUPLICATE_LABEL),
    ("labels.break_target", BREAK_TARGET),
    ("labels.continue_target", CONTINUE_TARGET),
    ("switch.duplicate_default", DUPLICATE_DEFAULT),
    ("throw.line_break", THROW_LINE_BREAK),
    ("control_flow.return_outside", RETURN_OUTSIDE),
    ("control_flow.static_return", STATIC_RETURN),
    ("control_flow.setter_value", SETTER_VALUE),
    ("loop_head.multiple_declarations", LOOP_MULTIPLE),
    ("loop_head.initializer", LOOP_INITIALIZER),
    ("loop_head.annotation", LOOP_ANNOTATION),
    ("loop_head.async_name", LOOP_ASYNC),
    ("loop_head.await_context", LOOP_AWAIT),
    ("loop_head.static_await", LOOP_STATIC),
    ("loop_head.destructured_in", LOOP_DESTRUCTURED),
    ("assignment_target.invalid", ASSIGNMENT_INVALID),
    ("assignment_target.optional", ASSIGNMENT_OPTIONAL),
    ("update_target.invalid", UPDATE_INVALID),
    ("update_target.optional", UPDATE_OPTIONAL),
    ("loop_target.invalid", LOOP_INVALID),
    ("loop_target.optional", LOOP_OPTIONAL),
    ("operator_check.coalescing", OPERATOR_COALESCING),
    ("operator_check.optional_tag", OPERATOR_OPTIONAL_TAG),
    ("operator_check.delete_operand", OPERATOR_DELETE_OPERAND),
    ("operator_check.delete_private", OPERATOR_DELETE_PRIVATE),
    ("meta_check.wrong_name", META_WRONG),
    ("meta_check.defer_call", META_DEFER),
    ("meta_check.new_target", META_NEW_TARGET),
    ("private_check.constructor", PRIVATE_RESERVED),
    ("private_check.outside_class", PRIVATE_OUTSIDE),
    ("private_check.position", PRIVATE_MISPLACED),
    ("super_check.computed", SUPER_COMPUTED),
    ("super_check.call", SUPER_CALL),
    ("super_check.member", SUPER_MEMBER),
    ("super_check.base", SUPER_BASE),
    ("rest_pattern.last", REST_LAST),
    ("rest_pattern.comma", REST_COMMA),
    ("rest_pattern.renamed", REST_RENAMED),
    ("rest_pattern.initializer", REST_INITIALIZER),
    ("spread_pattern.last_array", SPREAD_LAST_ARRAY),
    ("spread_pattern.last_object", SPREAD_LAST_OBJECT),
    ("spread_pattern.initializer", SPREAD_INITIALIZER),
    ("spread_pattern.nested", SPREAD_NESTED),
    ("spread_pattern.target", SPREAD_TARGET),
    ("spread_pattern.optional", SPREAD_OPTIONAL),
    ("object_check.cover_default", OBJECT_COVER),
    ("object_check.duplicate_data", 57),
    ("object_check.duplicate_method", 58),
    ("object_check.duplicate_accessor", 59),
    ("object_check.conflict", 60),
    ("object_check.optional", OBJECT_OPTIONAL),
    ("object_check.definite", OBJECT_DEFINITE),
    ("object_check.private_name", OBJECT_PRIVATE),
    ("object_check.bigint_name", OBJECT_BIGINT),
    ("object_check.computed_comma", OBJECT_COMMA),
    ("variable_context.unblocked", VARIABLE_UNBLOCKED),
    ("variable_context.resource_modifiers", RESOURCE_MODIFIERS),
    ("variable_context.await_using", AWAIT_USING),
    ("variable_context.static_resource", STATIC_RESOURCE),
    ("parameter_check.rest_last", 70),
    ("parameter_check.rest_comma", 71),
    ("parameter_check.rest_optional", 72),
    ("parameter_check.rest_initializer", 73),
    ("parameter_check.optional_initializer", 74),
    ("parameter_check.required_after_optional", 75),
    ("parameter_check.binding_optional", 76),
    ("parameter_check.bodyless_default", 77),
    ("receiver_check.placement", 78),
    ("receiver_check.constructor", 79),
    ("receiver_check.arrow", 80),
    ("receiver_check.accessor", 81),
    ("parameter_property.owner", 82),
    ("parameter_property.name", 83),
    ("parameter_property.pattern", 84),
    ("parameter_property.rest", 85),
    ("await_check.context", AWAIT_CONTEXT),
    ("await_check.static", AWAIT_STATIC),
    ("await_check.script", AWAIT_SCRIPT),
    ("yield_check.context", YIELD_CONTEXT),
    ("parameter_default.await", DEFAULT_AWAIT),
    ("parameter_default.yield", DEFAULT_YIELD),
    ("accessor_check.type_parameters", 92),
    ("accessor_check.getter_arity", 93),
    ("accessor_check.setter_arity", 94),
    ("accessor_check.setter_return", 95),
    ("accessor_check.setter_rest", 96),
    ("accessor_check.setter_optional", 97),
    ("accessor_check.setter_default", 98),
    ("accessor_check.missing_body", 99),
    ("accessor_check.abstract_body", 100),
    ("accessor_check.constructor_name", 101),
    ("constructor_check.type_parameters", 102),
    ("constructor_check.return_type", 103),
    ("method_check.object_modifiers", 104),
    ("method_check.optional", 105),
    ("method_check.definite", 106),
    ("method_check.missing_body", 107),
    ("method_check.abstract_body", 108),
    ("method_check.generator_name", 109),
    ("generator_check.ambient", 110),
    ("generator_check.missing_body", 111),
    ("heritage_check.repeat_extends", 112),
    ("heritage_check.late_extends", 113),
    ("heritage_check.repeat_implements", 114),
    ("heritage_check.interface_implements", 115),
    ("heritage_check.multiple_bases", 116),
    ("heritage_check.empty", 117),
    ("heritage_check.trailing_comma", 118),
    ("heritage_check.implements_name", 119),
    ("heritage_check.extends_name", 120),
    ("heritage_check.invalid_import", 121),
    ("class_private.static_instance", 122),
    ("class_private.duplicate", 123),
    ("field_check.constructor_name", 124),
    ("field_check.optional_accessor", 125),
    ("field_check.interface_initializer", 126),
    ("field_check.type_initializer", 127),
    ("field_check.definite_initializer", 128),
    ("field_check.definite_type", 129),
    ("field_check.definite_context", 130),
    ("field_check.abstract_initializer", FIELD_ABSTRACT),
    ("decorator_check.placement", 132),
    ("decorator_check.overload", 133),
    ("decorator_check.export_sides", 134),
    ("decorator_check.expression", 135),
    ("modifier_check.illegal", 136),
    ("modifier_check.duplicate", 137),
    ("modifier_check.visibility", 138),
    ("modifier_check.order", 139),
    ("modifier_check.conflict", 140),
    ("modifier_check.namespace_default", 141),
    ("modifier_check.abstract_owner", 142),
    ("modifier_check.private_visibility", 143),
    ("modifier_check.private_modifier", 144),
    ("modifier_check.async_owner", 145),
    ("modifier_check.async_ambient", 146),
    ("modifier_check.constructor", 147),
    ("modifier_check.parameter", 148),
    ("member_modifier.constant", 149),
    ("member_modifier.readonly", 150),
    ("member_modifier.accessor", 151),
    ("member_modifier.abstract", 152),
    ("member_modifier.type_member", 153),
    ("member_modifier.class_member", 154),
    ("member_modifier.module_member", 155),
    ("class_member_check.prototype", 156),
    ("class_member_check.accessor_abstract", 157),
    ("class_member_check.accessor_visibility", 158),
    ("overload_check.visibility", 159),
    ("overload_check.optional", 160),
    ("overload_check.abstract", 161),
    ("overload_check.static", 162),
    ("overload_check.name", 163),
    ("overload_check.constructor", 164),
    ("overload_check.missing", 165),
    ("overload_check.consecutive", 166),
    ("overload_check.multiple_constructors", 167),
    ("overload_check.multiple_functions", 168),
    ("overload_check.export", 169),
    ("overload_check.ambient", 170),
    ("generic_parameter.required", 171),
    ("generic_parameter.constraint", 172),
    ("generic_parameter.reserved", 173),
    ("generic_parameter.duplicate", 174),
    ("generic_parameter.modifier", 175),
    ("generic_parameter.variance", 176),
    ("generic_parameter.constant", 177),
    ("generic_parameter.repeated", 178),
    ("generic_parameter.order", 179),
    ("reserved_type_name.class", 180),
    ("reserved_type_name.enum", 181),
    ("reserved_type_name.interface", 182),
    ("reserved_type_name.alias", 183),
    ("angle_list.empty_parameters", 184),
    ("angle_list.empty_arguments", 185),
    ("angle_list.trailing_arguments", 186),
    ("tuple_check.required", TUPLE_REQUIRED),
    ("tuple_check.repeated_rest", TUPLE_REPEATED_REST),
    ("tuple_check.optional_after_rest", TUPLE_OPTIONAL_AFTER_REST),
    ("tuple_check.optional_rest", TUPLE_OPTIONAL_REST),
    ("tuple_check.trailing_optional", TUPLE_TRAILING_OPTIONAL),
    ("tuple_check.misplaced_rest", TUPLE_MISPLACED_REST),
    ("type_context.mapped_member", 193),
    ("type_context.mapped_property", 194),
    ("type_context.infer", 195),
    ("predicate_check.placement", 196),
    ("predicate_check.rest", 197),
    ("predicate_check.binding", 198),
    ("predicate_check.missing", 199),
    ("index_check.modifier", 200),
    ("index_check.arity", 201),
    ("index_check.trailing_comma", 202),
    ("index_check.rest", 203),
    ("index_check.parameter_modifier", 204),
    ("index_check.optional", 205),
    ("index_check.initializer", 206),
    ("index_check.untyped", 207),
    ("index_check.result", 208),
    ("type_operator_check.readonly", 209),
    ("type_operator_check.symbol", 210),
    ("type_operator_check.binding", 211),
    ("type_operator_check.variable", 212),
    ("type_operator_check.constant", 213),
    ("type_operator_check.class_property", 214),
    ("type_operator_check.property", 215),
    ("type_operator_check.placement", 216),
    ("module_placement.import", 217),
    ("module_placement.export", 218),
    ("module_placement.assignment", 219),
    ("module_placement.default", 220),
    ("module_placement.namespace", 221),
    ("module_placement.module", 222),
    ("module_placement.keyword", 223),
    ("ambient_check.declare", 224),
    ("ambient_check.implementation", 225),
    ("ambient_check.statement", 226),
    ("ambient_check.initializer", 227),
    ("ambient_check.constant", 228),
    ("ambient_check.redundant", 229),
    ("ambient_check.assignment", 230),
    ("ambient_module_check.quoted", 231),
    ("ambient_module_check.global", 232),
    ("ambient_module_check.augmentation", 233),
    ("ambient_module_check.relative", 234),
    ("ambient_module_check.nested", 235),
    ("ambient_module_check.exported", 236),
    ("ambient_module_check.pattern", 237),
    ("ambient_module_check.relative_reference", 238),
    ("ambient_module_check.augmentation_import", 239),
    ("ambient_module_check.augmentation_export", 240),
    ("namespace_check.external_import", 241),
    ("namespace_check.reexport", 242),
    ("namespace_check.local_export", 243),
    ("namespace_check.assignment", 244),
    ("namespace_check.default", 245),
    ("namespace_check.nested", 246),
    ("namespace_check.script", 247),
    ("namespace_check.declaration", 248),
    ("import_clause_check.type_default", 249),
    ("import_clause_check.defer_default", 250),
    ("import_clause_check.defer_named", 251),
    ("import_clause_check.type_import", 252),
    ("import_clause_check.type_export", 253),
    ("import_clause_check.type_alias", 254),
    ("import_clause_check.string_export", 255),
    ("import_clause_check.declare", 256),
    ("import_argument.module", 257),
    ("import_argument.type", 258),
    ("import_argument.call_type", 259),
    ("import_argument.arity", 260),
    ("import_argument.spread", 261),
    ("attribute_check.string", 262),
    ("attribute_check.count", 263),
    ("attribute_check.key", 264),
    ("attribute_check.mode", 265),
    ("attribute_check.type_only", 266),
    ("attribute_check.value_only", 267),
    ("attribute_check.obsolete", 268),
    ("regex_pattern.expected", 269),
    ("regex_pattern.unexpected", 270),
    ("regex_pattern.minimum", 271),
    ("regex_pattern.order", 272),
    ("regex_pattern.repeat", 273),
    ("regex_flag.unknown", 274),
    ("regex_flag.duplicate", 275),
    ("regex_flag.conflict", 276),
    ("regex_flag.toggle", 277),
    ("regex_flag.minus", 278),
    ("regex_group.name", 279),
    ("regex_group.duplicate_name", 280),
    ("regex_group.reference", 281),
    ("regex_group.unknown_name", 282),
    ("regex_group.unknown_index", 283),
    ("regex_group.no_capture", 284),
    ("regex_escape.control", 285),
    ("regex_escape.identity", 286),
    ("regex_escape.octal", 287),
    ("regex_escape.class_octal", 288),
    ("regex_escape.class_decimal", 289),
    ("regex_escape.unicode", 290),
    ("regex_escape.hex", 291),
    ("regex_escape.end", 292),
    ("regex_escape.scalar", 293),
    ("regex_escape.brace", 294),
    ("regex_class.endpoint", 295),
    ("regex_class.reversed", 296),
    ("regex_class.complement", 297),
    ("regex_class.mixed", 298),
    ("regex_class.operand", 299),
    ("regex_class.string_atom", 300),
    ("regex_class.string_brace", 301),
    ("regex_class.reserved", 302),
    ("regex_property.name_missing", 303),
    ("regex_property.name_invalid", 304),
    ("regex_property.value_missing", 305),
    ("regex_property.value_invalid", 306),
    ("regex_property.lone_missing", 307),
    ("regex_property.strings", 308),
    ("regex_property.lone_invalid", 309),
    ("regex_property.mode", 310),
    ("regex_property.braces", 311),
    ("variable_list.empty", VARIABLE_EMPTY),
    ("variable_list.trailing_comma", VARIABLE_TRAILING),
    ("variable_list.resource_in", RESOURCE_IN),
    ("variable_list.ambient_resource", RESOURCE_AMBIENT),
    ("variable_list.case_resource", RESOURCE_CASE),
    ("variable_binding.missing_initializer", BINDING_MISSING),
    ("variable_binding.destructuring", BINDING_DESTRUCTURING),
    ("variable_binding.resource_pattern", BINDING_RESOURCE),
    (
        "variable_binding.definite_initializer",
        DEFINITE_INITIALIZER,
    ),
    ("variable_binding.definite_type", DEFINITE_TYPE),
    ("variable_binding.definite_context", DEFINITE_CONTEXT),
    ("variable_binding.let_name", BINDING_LET),
    ("jsdoc_type_check.documentation_only", 324),
    ("jsdoc_type_check.prefix", 325),
    ("jsdoc_type_check.postfix", 326),
    ("jsdoc_type_check.dotted_arguments", 327),
    ("enum_member_check.private_name", ENUM_MEMBER_PRIVATE_NAME),
    ("duplicate_jsx_attribute.repeated_name", JSX_REPEATED_NAME),
    ("jsx_check.empty_attribute", JSX_EMPTY_ATTRIBUTE),
    ("jsx_check.comma_expression", JSX_COMMA_EXPRESSION),
    ("angle_check.assertion", ANGLE_ASSERTION),
    ("angle_check.arrow", ANGLE_ARROW),
    ("dynamic_name.enum_member", 334),
    ("dynamic_name.class_field", 335),
    ("dynamic_name.interface_member", 336),
    ("dynamic_name.type_member", 337),
    ("dynamic_name.ambient_method", 338),
    ("dynamic_name.overload", 339),
    ("form_check.import_modifier", 340),
    ("form_check.assignment_modifier", 341),
    ("form_check.object_accessor", 342),
    ("form_check.type_accessor", 343),
    ("form_check.unblocked_type", 344),
    ("form_check.arrow_line_break", 345),
    ("form_check.empty_branch", 346),
    ("form_check.catch_initializer", 347),
    ("form_check.unnamed_class", 348),
    ("form_check.const_assertion", 349),
    ("form_check.private_property", 350),
    ("form_check.private_method", 351),
];

pub(super) fn registry() -> String {
    let rows = CHECKS
        .iter()
        .map(|(id, rank)| format!(r#"["{id}",{rank}]"#))
        .collect::<Vec<_>>()
        .join(",");
    format!("[{rows}]")
}

fn issue(hit: Issue) -> io::Result<String> {
    let Issue {
        priority,
        span: Span { start, stop },
    } = hit;
    let (id, _) = CHECKS
        .iter()
        .find(|(_, rank)| *rank == priority)
        .ok_or_else(|| io::Error::other("unregistered syntax check priority"))?;
    Ok(format!(r#"["{id}",[{start},{stop}],{priority}]"#))
}

fn span(file: &full::SourceFile, node: Handle) -> io::Result<String> {
    let Span { start, stop } = full::check_view::header(file, node)
        .ok_or(io::ErrorKind::InvalidData)?
        .span;
    Ok(format!("[{start},{stop}]"))
}

fn position(file: &full::SourceFile, node: Handle, path: &Stack) -> io::Result<String> {
    let range = span(file, node)?;
    let depth = path.depth();
    let edge = if let Some(frame) = path.ancestor(0) {
        let parent = span(file, frame.parent)?;
        format!("[{parent},{},{}]", frame.rest.slot, frame.role.0)
    } else {
        String::from("null")
    };
    Ok(format!("[{range},{depth},{edge}]"))
}

#[derive(Default)]
struct Log {
    hits: Vec<Issue>,
    groups: Vec<String>,
    visits: Vec<io::Result<String>>,
}

impl Log {
    fn spans(&mut self, rows: &[(usize, Option<Span>)]) {
        for &(priority, span) in rows {
            if let Some(span) = span {
                self.hits.push(Issue { priority, span });
            }
        }
    }

    fn openings(&mut self, values: &Candidates) {
        self.spans(&[
            (DIRECTIVE_PARAMETER, values.directives.parameter),
            (DIRECTIVE_STATEMENT, values.directives.statement),
            (STRICT_RESERVED, values.names.reserved),
            (STRICT_CONTEXTUAL, values.names.contextual),
            (STRICT_RESTRICTED, values.names.restricted),
            (STRICT_WITH, values.names.with_statement),
            (STRICT_DELETE, values.names.delete_identifier),
            (STRICT_LABEL, values.names.labelled_declaration),
        ]);
    }

    fn flow(&mut self, values: &Candidates) {
        let flow = &values.abrupt;
        let jumps = &flow.control.jumps;
        let returns = &flow.control.returns;
        let head = &values.loop_head;
        let target = &values.loop_target;
        let op = &values.operators;
        self.spans(&[
            (UNBOUND_BREAK, jumps.unbound_break),
            (UNBOUND_CONTINUE, jumps.unbound_continue),
            (CROSS_FUNCTION, jumps.crossing),
            (DUPLICATE_LABEL, flow.labels.duplicate),
            (BREAK_TARGET, flow.labels.break_target),
            (CONTINUE_TARGET, flow.labels.continue_target),
            (DUPLICATE_DEFAULT, flow.duplicate),
            (THROW_LINE_BREAK, flow.line),
            (RETURN_OUTSIDE, returns.outside),
            (STATIC_RETURN, returns.in_static),
            (SETTER_VALUE, returns.setter),
            (LOOP_MULTIPLE, head.declarations.multiple),
            (LOOP_INITIALIZER, head.declarations.initialized),
            (LOOP_ANNOTATION, head.declarations.annotated),
            (LOOP_ASYNC, head.async_name),
            (LOOP_AWAIT, head.waiting.context),
            (LOOP_STATIC, head.waiting.in_static),
            (LOOP_DESTRUCTURED, head.destructured),
            (ASSIGNMENT_INVALID, values.assignment_target.invalid),
            (ASSIGNMENT_OPTIONAL, values.assignment_target.optional),
            (UPDATE_INVALID, values.update_target.invalid),
            (UPDATE_OPTIONAL, values.update_target.optional),
            (LOOP_INVALID, target.invalid),
            (LOOP_OPTIONAL, target.optional),
            (OPERATOR_COALESCING, op.coalescing),
            (OPERATOR_OPTIONAL_TAG, op.optional_tag),
            (OPERATOR_DELETE_OPERAND, op.delete_operand),
            (OPERATOR_DELETE_PRIVATE, op.delete_private),
        ]);
    }

    fn names(&mut self, values: &Candidates) {
        self.spans(&[
            (META_WRONG, values.meta.wrong),
            (META_DEFER, values.meta.missing_call),
            (META_NEW_TARGET, values.meta.new_target),
            (PRIVATE_RESERVED, values.private_use.reserved),
            (PRIVATE_OUTSIDE, values.private_use.outside),
            (PRIVATE_MISPLACED, values.private_use.misplaced),
            (SUPER_COMPUTED, values.super_use.computed),
            (SUPER_CALL, values.super_use.call),
            (SUPER_MEMBER, values.super_use.member),
            (SUPER_BASE, values.super_use.base),
            (REST_LAST, values.rest.last),
            (REST_COMMA, values.rest.comma),
            (REST_RENAMED, values.rest.renamed),
            (REST_INITIALIZER, values.rest.initializer),
            (SPREAD_LAST_ARRAY, values.spread.last_array),
            (SPREAD_LAST_OBJECT, values.spread.last_object),
            (SPREAD_INITIALIZER, values.spread.initializer),
            (SPREAD_NESTED, values.spread.nested),
            (SPREAD_TARGET, values.spread.target),
            (SPREAD_OPTIONAL, values.spread.optional),
            (OBJECT_COVER, values.objects.cover),
        ]);
        self.hits.extend(values.objects.problem);
        self.spans(&[
            (OBJECT_OPTIONAL, values.objects.optional),
            (OBJECT_DEFINITE, values.objects.definite),
            (OBJECT_PRIVATE, values.objects.private_name),
            (OBJECT_BIGINT, values.objects.bigint_name),
            (OBJECT_COMMA, values.objects.computed_comma),
            (VARIABLE_UNBLOCKED, values.resources.unblocked),
            (RESOURCE_MODIFIERS, values.resources.resource_modifiers),
            (AWAIT_USING, values.resources.await_using),
            (STATIC_RESOURCE, values.resources.static_resource),
        ]);
    }

    fn members(&mut self, values: &Candidates) {
        self.hits.extend(values.parameters);
        self.hits.extend(values.receiver);
        self.hits.extend(values.property);
        self.spans(&[
            (AWAIT_CONTEXT, values.waits.context),
            (AWAIT_STATIC, values.waits.in_static),
            (AWAIT_SCRIPT, values.waits.script),
            (YIELD_CONTEXT, values.yields),
            (DEFAULT_AWAIT, values.defaults.awaits),
            (DEFAULT_YIELD, values.defaults.yields),
        ]);
        self.hits.extend(values.accessor);
        self.hits.extend(values.ctor);
        self.hits.extend(values.method);
        self.hits.extend(values.generator);
        self.hits.extend(values.heritage);
        self.hits.extend(values.class_private);
        self.hits.extend(values.fields.problem);
        self.spans(&[(FIELD_ABSTRACT, values.fields.initializer)]);
        self.hits.extend(values.decorator);
        self.hits.extend(values.members.modifiers);
        self.hits.extend(values.members.member_modifier);
        self.hits.extend(values.members.class_member);
        self.hits.extend(values.overload);
        self.hits.extend(values.generic_parameter);
        self.hits.extend(values.reserved_name);
        self.hits.extend(values.angles);
    }

    fn types(&mut self, values: &Candidates) {
        let tuple = &values.tuples;
        self.spans(&[
            (TUPLE_REQUIRED, tuple.required),
            (TUPLE_REPEATED_REST, tuple.repeated),
            (TUPLE_OPTIONAL_AFTER_REST, tuple.after_rest),
            (TUPLE_OPTIONAL_REST, tuple.optional_rest),
            (TUPLE_TRAILING_OPTIONAL, tuple.trailing),
            (TUPLE_MISPLACED_REST, tuple.misplaced),
        ]);
        self.hits.extend(values.type_context);
        self.hits.extend(values.predicate);
        self.hits.extend(values.indices.first);
        self.hits.extend(values.indices.second);
        self.hits.extend(values.type_operator);
        self.hits.extend(values.placement);
        self.hits.extend(values.ambient);
        self.hits.extend(values.ambient_module);
        self.hits.extend(values.namespaces);
        self.hits.extend(values.import_clause);
        self.hits.extend(values.import_argument);
        self.hits.extend(values.attributes);
        self.spans(&[
            (VARIABLE_EMPTY, values.variables.empty),
            (VARIABLE_TRAILING, values.variables.trailing_comma),
            (RESOURCE_IN, values.variables.resource_in),
            (RESOURCE_AMBIENT, values.variables.ambient_resource),
            (RESOURCE_CASE, values.variables.case_resource),
            (BINDING_MISSING, values.binding.missing_initializer),
            (BINDING_DESTRUCTURING, values.binding.destructuring),
            (BINDING_RESOURCE, values.binding.resource_pattern),
            (DEFINITE_INITIALIZER, values.binding.definite_initializer),
            (DEFINITE_TYPE, values.binding.definite_type),
            (DEFINITE_CONTEXT, values.binding.definite_context),
            (BINDING_LET, values.binding.let_name),
        ]);
        self.hits.extend(values.leaves.jsdoc);
        self.hits.extend(values.leaves.dialect);
        self.hits.extend(values.leaves.dynamic_name);
        self.hits.extend(values.leaves.form);
        self.hits.extend(values.leaves.regex);
    }

    fn record(&mut self, values: &Candidates) {
        let before = self.hits.len();
        self.openings(values);
        self.flow(values);
        self.names(values);
        self.members(values);
        self.types(values);
        let count = self.hits.len() - before;
        if count != 0 {
            self.groups.push(format!("[{},{count}]", self.visits.len()));
        }
    }
}

struct Recording<'a> {
    file: &'a full::SourceFile,
    suite: Suite<'a>,
    log: Mutex<Log>,
}

impl View for Recording<'_> {
    fn next(&self, parent: Handle, cursor: Cursor) -> Option<Edge> {
        self.suite.next(parent, cursor)
    }

    fn visit(&self, node: Handle, path: &Stack, progress: Progress) -> Progress {
        let (hits, memo) = self.suite.survey(node, path, progress.memo);
        let Some(hits) = hits else {
            return Progress {
                best: progress.best,
                memo,
            };
        };
        let mut log = self.log.lock().unwrap_or_else(PoisonError::into_inner);
        log.record(&hits);
        log.visits.push(position(self.file, node, path));
        drop(log);
        Progress {
            best: merge_local(&hits, progress.best),
            memo,
        }
    }
}

fn same_file(src: &[u8], raw: &full::SourceFile, checked: &full::SourceFile) -> io::Result<bool> {
    Ok(discriminant(&raw.kind()) == discriminant(&checked.kind())
        && discriminant(&raw.state().mode) == discriminant(&checked.state().mode)
        && discriminant(&raw.module()) == discriminant(&checked.module())
        && raw.reparse().as_ref().map(discriminant) == checked.reparse().as_ref().map(discriminant)
        && super::source_snapshot(src, raw)? == super::source_snapshot(src, checked)?)
}

pub(super) fn row(src: &[u8], mode: Mode, ext: &str) -> io::Result<String> {
    let kind = super::file_kind(ext)?;
    let parsed = full::parse_source_file(src, kind, 256)
        .map_err(|_| io::Error::other("expected raw source file for checked comparison"))?;
    if discriminant(&parsed.kind()) != discriminant(&kind)
        || discriminant(&parsed.state().mode) != discriminant(&mode)
    {
        return Err(io::Error::other("checked file changed suffix or mode"));
    }
    let probe = Recording {
        file: &parsed,
        suite: Suite::new(src, &parsed),
        log: Mutex::default(),
    };
    let best = walk(&probe, usize::MAX)
        .map_err(|_| io::Error::other("checked traversal capacity exceeded"))?;
    let first = best
        .map(issue)
        .transpose()?
        .unwrap_or_else(|| "null".into());
    let published = match full::checked::read(src, kind, 256, usize::MAX) {
        Ok(file) => {
            if !same_file(src, &parsed, &file)? {
                return Err(io::Error::other("checker changed the selected source file"));
            }
            String::from("null")
        }
        Err(full::checked::Error::Violation(hit)) => issue(hit)?,
        Err(full::checked::Error::File(_) | full::checked::Error::Capacity) => {
            return Err(io::Error::other("unexpected checked source failure"));
        }
    };
    if first != published {
        return Err(io::Error::other(
            "published check differs from recorded traversal",
        ));
    }
    let log = probe
        .log
        .into_inner()
        .map_err(|_| io::Error::other("poisoned check log"))?;
    let all = log
        .hits
        .into_iter()
        .map(issue)
        .collect::<io::Result<Vec<_>>>()?
        .join(",");
    let groups = log.groups.join(",");
    let visits = log
        .visits
        .into_iter()
        .collect::<io::Result<Vec<_>>>()?
        .join(",");
    let indicator = super::file_indicator(parsed.state(), parsed.indicator())?;
    let reparsed = parsed.reparsed();
    let dynamic = parsed.possibly_contains_dynamic_import();
    let meta = parsed.possibly_contains_import_meta();
    let mut row = format!(
        "{{\"first\":{first},\"all\":[{all}],\"groups\":[{groups}],\"visits\":[{visits}],\
         \"reparsed\":{reparsed},\"indicator\":{indicator},\"hints\":[{dynamic},{meta}]}}"
    );
    super::super::append_trace(&mut row, parsed.trace())?;
    Ok(row)
}
