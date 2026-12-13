from __future__ import annotations

import re
import sys
from pathlib import Path

from check_grammar import GRAMMAR, PARSER, listed, read_rules, required, sources

PLACEMENT = {
    "argument": [
        "arguments",
        "args",
        "kwargs",
        "starred_expression",
        "kwarg_or_starred",
        "kwarg_or_double_starred",
    ],
    "compound": [
        "compound_stmt",
        "block",
        "decorators",
        "if_stmt",
        "elif_stmt",
        "else_block",
        "while_stmt",
        "for_stmt",
        "with_stmt",
        "with_item",
        "try_stmt",
        "except_block",
        "except_star_block",
        "finally_block",
    ],
    "comprehension": [
        "for_if_clauses",
        "for_if_clause",
        "listcomp",
        "setcomp",
        "genexp",
        "dictcomp",
    ],
    "definition": [
        "function_def",
        "function_def_raw",
        "func_type_comment",
        "class_def",
        "class_def_raw",
    ],
    "display": [
        "group",
        "tuple",
        "list",
        "set",
        "slices",
        "slice",
        "dict",
        "double_starred_kvpairs",
        "double_starred_kvpair",
        "kvpair",
    ],
    "expression": [
        "compare_op_bitwise_or_pair",
        "eq_bitwise_or",
        "noteq_bitwise_or",
        "lte_bitwise_or",
        "lt_bitwise_or",
        "gte_bitwise_or",
        "gt_bitwise_or",
        "notin_bitwise_or",
        "in_bitwise_or",
        "isnot_bitwise_or",
        "is_bitwise_or",
        "expressions",
        "yield_expr",
        "star_named_expressions",
        "star_named_expression",
        "assignment_expression",
        "named_expression",
    ],
    "import": [
        "import_name",
        "import_from",
        "import_from_targets",
        "import_from_as_names",
        "import_from_as_name",
        "dotted_as_names",
        "dotted_as_name",
        "dotted_name",
    ],
    "lambda": [
        "lambdef",
        "lambda_params",
        "lambda_parameters",
        "lambda_slash_no_default",
        "lambda_slash_with_default",
        "lambda_star_etc",
        "lambda_kwds",
        "lambda_param_no_default",
        "lambda_param_with_default",
        "lambda_param_maybe_default",
        "lambda_param",
    ],
    "parameter": [
        "params",
        "parameters",
        "slash_no_default",
        "slash_with_default",
        "star_etc",
        "kwds",
        "param_no_default",
        "param_no_default_star_annotation",
        "param_with_default",
        "param_maybe_default",
        "param",
        "param_star_annotation",
        "annotation",
        "star_annotation",
        "default",
    ],
    "pattern": [
        "match_stmt",
        "subject_expr",
        "case_block",
        "guard",
        "patterns",
        "pattern",
        "as_pattern",
        "or_pattern",
        "closed_pattern",
        "literal_pattern",
        "literal_expr",
        "complex_number",
        "signed_number",
        "signed_real_number",
        "real_number",
        "imaginary_number",
        "capture_pattern",
        "pattern_capture_target",
        "wildcard_pattern",
        "value_pattern",
        "attr",
        "name_or_attr",
        "group_pattern",
        "sequence_pattern",
        "open_sequence_pattern",
        "maybe_sequence_pattern",
        "maybe_star_pattern",
        "star_pattern",
        "mapping_pattern",
        "items_pattern",
        "key_value_pattern",
        "double_star_pattern",
        "class_pattern",
        "positional_patterns",
        "keyword_patterns",
        "keyword_pattern",
    ],
    "statement": [
        "assignment",
        "annotated_rhs",
        "augassign",
        "return_stmt",
        "raise_stmt",
        "break_stmt",
        "continue_stmt",
        "global_stmt",
        "nonlocal_stmt",
        "del_stmt",
        "yield_stmt",
        "assert_stmt",
        "import_stmt",
    ],
    "string": [
        "string",
        "strings",
        "fstring",
        "fstring_middle",
        "fstring_replacement_field",
        "fstring_conversion",
        "fstring_full_format_spec",
        "fstring_format_spec",
        "tstring",
        "tstring_middle",
        "tstring_replacement_field",
        "tstring_full_format_spec",
        "tstring_format_spec",
        "tstring_format_spec_replacement_field",
    ],
    "target": [
        "star_targets",
        "star_targets_list_seq",
        "star_targets_tuple_seq",
        "star_target",
        "target_with_star_atom",
        "star_atom",
        "single_target",
        "single_subscript_attribute_target",
        "t_primary",
        "t_lookahead",
        "del_targets",
        "del_target",
        "del_t_atom",
    ],
    "type_param": [
        "type_alias",
        "type_params",
        "type_param_seq",
        "type_param",
        "type_param_bound",
        "type_param_default",
        "type_param_starred_default",
    ],
}

HEADER = "use super::{Parser, Step, not_yet};\nuse crate::tree::NodeId;\n"
ATTRIBUTE = '#[expect(dead_code, reason = "a stub until its rule is written")]\n'
STUB = (
    "pub(super) fn parse_{name}(\n"
    "    _source: &[u8],\n"
    "    _state: &mut Parser,\n"
    "    _pos: usize,\n"
    "    _budget: usize,\n"
    ") -> Step<NodeId> {{\n"
    "    not_yet()\n"
    "}}\n"
)


def declare_module(module: str) -> None:
    path = PARSER / "parser.rs"
    lines = path.read_text().splitlines()
    count = 0
    while re.fullmatch(r"mod \w+;", lines[count]):
        count += 1
    declared = sorted({*lines[:count], f"mod {module};"})
    path.write_text("\n".join([*declared, *lines[count:]]) + "\n")


def main() -> int:
    wanted = [rule.name for rule in required(read_rules(GRAMMAR / "python.gram"))]
    pending = listed(GRAMMAR / "pending_functions.txt")
    placed = {name: module for module, names in PLACEMENT.items() for name in names}
    unplaced = [name for name in pending if name not in placed]
    if unplaced:
        print("no file for: " + ", ".join(unplaced))
        return 1
    rust = sources(PARSER, ".rs")
    for module in PLACEMENT:
        path = PARSER / "parser" / f"{module}.rs"
        missing = [
            name
            for name in PLACEMENT[module]
            if name in wanted and name in pending and re.search(rf"\bfn parse_{name}\b", rust) is None
        ]
        if not missing:
            continue
        text = path.read_text() if path.exists() else HEADER
        body = "".join("\n" + ATTRIBUTE + STUB.format(name=name) for name in missing)
        path.write_text(text + body)
        declare_module(module)
    return 0


if __name__ == "__main__":
    sys.exit(main())
