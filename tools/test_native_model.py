import __future__
import re
import tempfile
import unicodedata
import unittest
from pathlib import Path
from unittest.mock import patch

import native_actions
import native_atoms
import native_batch
import native_binary
import native_bytes
import native_check
import native_choices
import native_collect
import native_comparisons
import native_file
import native_guards
import native_keywords
import native_lists
import native_model
import native_rules
import native_unicode
import native_xid
import port_runtime

WIDEN = """#[total]
fn widen(value: u32) -> usize
    ensures { result ≡ value }
{
    value as usize
}
"""


class ImplementationLinks(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.source = self.root / "src/parser/action.rt"
        self.source.parent.mkdir(parents=True)
        self.lib = self.root / "proofs/Lib.antt"
        self.lib.parent.mkdir()
        self.lib.write_text("from Rattle.seedbed_python.crate.needs use\n    other-goal\n")

    def link(self):
        native_model.contract(self.root, "parser/action", "widen", "value", "result ≡ value", "Widen", "widen")

    def test_memo_slots_preserve_native_contracts_and_use_extracted_operations(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        native_model.memo_slots(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", linked).split())
        self.assertIn("ensures slot { result ≡ memo.index rule }", linked)
        self.assertIn("ensures exact { result ≡ memo.encode entry }", linked)
        self.assertIn("ensures { memo.Decodes slot result }", linked)
        self.assertIn("parser-memo_put-check_bound-in-Some-allowed known", self.lib.read_text())
        for fn, module, model, arg in (("memo_index", "memoslots", "Index", "rule"),
                                       ("encode_memo", "memoencode", "Encode", "entry"),
                                       ("decode_memo", "memoslots", "Decode", "slot")):
            self.assertIn(f"ensures model {{ {module}.{model} {arg} result }}", linked)
            self.assertIn(f"parser-{fn}-returns-clause-model known = memo_{model.lower()}_model known.args.{arg} _",
                          self.lib.read_text())

    def test_memo_access_preserves_the_storage_rules_and_covers_every_return(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        memo = self.root / "specs/Memo.antt"
        memo.parent.mkdir()
        spec = (native_model.link.RATTLE / "specs/Memo.antt").read_text()
        memo.write_text(spec)
        proofs = (native_model.link.RATTLE / "proofs/Lib.antt").read_text()
        written = proofs.split("\nparser-memo_put-returns known =\n", 1)[1].split("\n\n", 1)[0]
        self.lib.write_text(self.lib.read_text() + f"\nparser-memo_put-returns known =\n{written}\n\n")
        native_model.memo_access(self.root)
        self.assertEqual(port_runtime.erase("parser", original).split(),
                         port_runtime.erase("parser", source.read_text()).split())
        linked = memo.read_text()
        for name in ("ReadsSlot", "ReadsRow", "reserve", "direct", "spill"):
            self.assertIn(f"abbrev pub {name} :", linked)
            linked = linked.replace(f"abbrev pub {name} :", f"abbrev {name} :")
        self.assertIn("pub index_bound :", linked)
        self.assertEqual(linked.replace("pub index_bound :", "index_bound :"), spec)
        for suffix in ("-then-pos-len", "-then-index-lt2", "-then-extra-len", ""):
            clause = f"parser-memo_get-returns{suffix}-clause-model known = memo_get_model"
            self.assertIn(clause + " known.args.state.now known.args.pos known.args.rule _", self.lib.read_text())
        self.assertIn("ensures { Located memo.old memo.new pos result }", source.read_text())
        self.assertEqual(self.lib.read_text().count("known.ranges.memo-extra-facts.0"), 3)
        self.assertEqual(self.lib.read_text().count("known.ranges.state-memo-extra-facts.0"), 2)
        for suffix in ("-then-extra-ne0", "-else-try_from", ""):
            clause = f"parser-extra_index-returns{suffix}-clause-model known = extra_index_model"
            self.assertIn(clause + " known.args.memo.old known.args.memo.new known.args.pos _ known.requires",
                          self.lib.read_text())
        self.assertIn("ensures { memo.Writes state.old state.new pos rule entry }", source.read_text())
        self.assertIn("ensures model { memowrite.Put state.old state.new pos rule entry }", source.read_text())
        for suffix, evidence in (("-then-pos-len", "grind with_elements"), ("", written.strip())):
            clause = f"parser-memo_put-returns{suffix}-clause-model known = memo_put_model"
            self.assertIn(clause + " known.args.state.old known.args.state.new known.args.pos known.args.rule "
                          f"known.args.entry ({evidence})", self.lib.read_text())
        self.assertIn("ensures result_hit { result ≡ Ok found }", source.read_text())
        self.assertIn("ensures model { remember.Remember state.old state.new pos rule found result }", source.read_text())
        for suffix, call in (("-else-found", "memo_put"), ("", "memo_put-2")):
            clause = f"parser-remember-returns{suffix}-clause-model known = remember_model"
            self.assertIn(clause + " known.args.state.old known.args.state.new known.args.pos known.args.rule "
                          f"known.args.found _ _ known.{call}.ensures.model", self.lib.read_text())

    def test_cached_parser_calls_keep_inlining_and_use_the_observed_read(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        native_model.cached_calls(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", linked).split())
        self.assertIn("#[inline(always)]\nfn memoized(", linked)
        self.assertIn("#[inline]\nfn left_recursive(", linked)
        self.assertEqual(linked.count("use Rattle.seedbed_python.specs.ColdMemo as coldmemo"), 1)
        self.assertIn("ensures model { stopgrowth.Stop state.now rule pos end result }", linked)
        for suffix in ("-then-end-pos", ""):
            clause = f"parser-stop_growth-returns{suffix}-clause-model known = stop_model"
            self.assertIn(clause + " known.args.state.now known.args.rule known.args.pos known.args.end _",
                          self.lib.read_text())
        self.assertIn("coldmemo.Lookup source.now state.old state.new pos budget rule result", linked)
        for suffix in ("-in_err-found", ""):
            clause = f"parser-memoized-returns{suffix}-clause-model known = lookup_model"
            self.assertIn(clause + " known.args.source.now known.args.state.old known.args.state.new known.args.pos "
                          "known.args.budget known.args.rule _ known.memo_get.result known.memo_get.ensures.model",
                          self.lib.read_text())
            body = self.lib.read_text().split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("memo_dispatch-found.ensures.model", body)
            self.assertEqual("way.remember.ensures" in body, suffix == "")

    def test_memoized_operands_follow_dispatch_on_unknown_entries(self):
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.operand_memo(self.root)
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertIn("way.bitwise_or_raw.ensures.binary", proof)
        self.assertIn("way.star_expression_raw.ensures.built", proof)
        self.assertEqual(proof.count("known.memoized.ensures.operand"), 1)
        self.assertEqual(proof.count("memo_dispatch-found.ensures.operand"), 2)
        self.assertIn("way.remember.ensures", proof)

    def test_disjunction_uses_memo_dispatch_except_in_the_conditional_body(self):
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.disjunction(self.root)
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertIn("way.disjunction_raw.ensures.logic", proof)
        self.assertEqual(proof.count("memo_dispatch-found.ensures.disjunction"), 2)
        self.assertIn("way.remember.ensures", proof)
        self.assertIn("known.memoized.ensures.disjunction refl", proof)
        self.assertIn("known.disjunction_raw.ensures.logic", proof)

    def test_conditional_preserves_each_fallback_and_finishes_only_after_else(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.conditional(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count(" = conditional_model "), 10)
        self.assertEqual(proof.count("known.conditional_body-found.ensures.logic"), 9)
        self.assertEqual(proof.count("known.parse_disjunction-found.ensures.logic"), 6)
        self.assertEqual(proof.count("known.parse_expression-found.ensures.expr f"), 3)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)
        self.assertIn("known.in_err-found-3.field-0", proof)
        self.assertIn("known.in-Some-found-2.field-0", proof)

    def test_expression_falls_back_to_lambda_only_on_a_conditional_miss(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.lambda_expression(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count(" = lambda_model "), 8)
        self.assertEqual(proof.count("known.conditional-found.ensures.condition f"), 3)
        self.assertEqual(proof.count("known.parse_lambdef.ensures.lambda f"), 1)
        self.assertEqual(proof.count("empty_arguments-args.ensures.model"), 2)
        self.assertNotIn("known.parse_lambda_params-found.ensures.ordered", proof)
        self.assertEqual(proof.count("known.parse_lambda_params-found.ensures.model"),
                         proof.count("lambdaready.lambda_ready known.args.source.now f"))
        self.assertIn("known.parse_expression-found.ensures.expr f", proof)

    def test_starred_entry_uses_bitwise_or_before_retrying_expression(self):
        for path in ("src/parser.rt", "src/parser/expression.rt"):
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.star_entry(self.root)
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertIn("way.star_expression_raw.ensures.star", proof)
        self.assertIn("(known.memoized.ensures.star f)", proof)
        self.assertEqual(proof.count("known.parse_bitwise_or-found.ensures.operand f"), 3)
        self.assertEqual(proof.count("known.starred-found.ensures.star f"), 3)
        self.assertEqual(proof.count("known.parse_expression.ensures.expr f"), 2)

    def test_expression_shortcut_uses_the_primary_result_only_at_a_boundary(self):
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.primary_entry(self.root)
        native_model.expression_entry(self.root)
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count(" = raw_expression_model "), 4)
        self.assertEqual(proof.count("parse_primary-found.ensures.nested f"), 3)
        self.assertIn("way.grow.ensures.primary", proof)
        self.assertIn("(known.left_recursive.ensures.model, known.left_recursive.ensures.primary)", proof)
        self.assertIn("parse_primary-returns-in_err-budget-clause-nested", proof)
        self.assertIn("parse_primary-returns-clause-nested known = nested_primary", proof)
        self.assertNotIn("parse_primary-found.ensures.primary", proof)
        self.assertEqual(proof.count("known.expression_full.ensures.full f"), 3)
        self.assertEqual(proof.count("ends_expression.ensures.model"), 2)
        self.assertIn("way.expression_raw.ensures.expr", proof)
        self.assertIn("known.memoized.ensures.expr f refl", proof)

    def test_primary_growth_uses_the_same_field_action_as_patterns(self):
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.primary_raw(self.root)
        for name in ("parser", "parser/expression"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertIn("way.primary_raw.ensures.member n", proof)
        self.assertEqual(proof.count("known.subscript-found.ensures.member n"), 3)
        self.assertEqual(proof.count("known.call_with_generator-found.ensures.member n"), 7)
        self.assertEqual(proof.count("known.call-found.ensures.member n"), 5)
        self.assertEqual(proof.count("known.attribute-found.ensures.member"), 9)
        self.assertEqual(proof.count("known.parse_primary-found.ensures.whole ready"), 4)
        self.assertIn("known.element-value.value", proof)
        for child, count in (("call_with_generator", 7), ("call", 5), ("subscript", 3)):
            self.assertEqual(proof.count(f"known.{child}-found.ensures.member"), count)
        self.assertEqual(proof.count("known.parse_atom.ensures.display"), 1)

    def test_primary_suffixes_follow_generator_cached_and_reparsed_arguments(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.primary_tails(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_primary-found.ensures.whole ready"), 25)
        self.assertEqual(proof.count("known.parse_genexp-found.ensures.comprehension"), 5)
        self.assertEqual(proof.count("known.parse_slices-found.ensures.tuple"), 4)
        self.assertEqual(proof.count("known.cached_argument.ensures.model"), 8)
        self.assertEqual(proof.count("known.parse_arguments-found.ensures.model"), 5)
        self.assertEqual(proof.count("known.finish.ensures.model"), 3)
        self.assertEqual(proof.count("known.finish-2.ensures.model"), 1)
        self.assertIn("known.in_err-found-2.field-0", proof)
        self.assertEqual(proof.count("known.singleton_seq.ensures.model"), 3)
        self.assertEqual(proof.count("known.add_list-args.ensures.model"), 6)
        self.assertEqual(proof.count("known.add_list-keywords.ensures.model"), 4)
        self.assertEqual(proof.count("known.add_list-args-2.ensures.model"), 3)
        self.assertEqual(proof.count("known.add_list-keywords-2.ensures.model"), 2)

    def test_dictionary_entries_distinguish_colons_and_unpacking(self):
        path = "src/parser/display.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.dict_pairs(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_expression-found.ensures.expr level"), 6)
        self.assertEqual(proof.count("known.parse_expression-found-2.ensures.expr level"), 3)
        self.assertEqual(proof.count("known.parse_bitwise_or-found.ensures.operand"), 3)
        self.assertEqual(proof.count("known.unpacked_pair-found.ensures.model"), 3)
        self.assertEqual(proof.count("known.parse_kvpair.ensures.model level"), 1)
        self.assertEqual(proof.count("known.parse_double_starred_kvpair.ensures.model level"), 1)

    def test_dictionary_loop_stops_before_the_optional_trailing_comma(self):
        path = "src/parser/display.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.lib.with_name("Invariants.antt")
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.dict_gather(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("TrackDict (expressionentry.roll level)", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.comma_pair-found.ensures.model level"), 3)
        self.assertEqual(proof.count("known.repeat_pairs-sequence.ensures.model level"), 2)
        self.assertEqual(proof.count("known.optional-end.ensures.model"), 1)
        for column in ("keys", "values"):
            self.assertEqual(proof.count(f"known.ranges-loop-found.sequence-{column}-facts"), 1)
        self.assertIn("known.after-match-found-2.branch", proof)
        self.assertIn("known.in_err-sequence.is", proof)

    def test_dictionary_display_checks_the_closing_brace_before_allocating(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.dict_display(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_double_starred_kvpairs-found.ensures.model level"), 5)
        self.assertEqual(proof.count("known.match-found.branch"), 4)
        self.assertEqual(proof.count("known.add_optional_list-keys.ensures.model"), 3)
        self.assertEqual(proof.count("known.add_list-values.ensures.model"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)

    def test_slice_range_keeps_lower_upper_and_step_errors_separate(self):
        path = "src/parser/display.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.slice_bounds(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_expression-found.ensures.expr"), 2)
        for child, count in (("optional_expression-lower", 5), ("optional_expression-upper", 3), ("slice_step-step", 2)):
            self.assertEqual(proof.count(f"known.{child}.ensures.bound n"), count)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)
        self.assertIn("known.optional_expression.ensures.bound", proof)

    def test_slices_try_named_and_starred_fallbacks_only_after_a_miss(self):
        modules = ("parser/expression", "parser/display", "parser/argument")
        for module in modules:
            path = f"src/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.slice_choices(self.root)
        for module in modules:
            path = f"src/{module}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(module, original).split(), port_runtime.erase(module, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_named_expression.ensures.named"), 1)
        self.assertEqual(proof.count("known.parse_starred_expression.ensures.slice n"), 1)
        self.assertEqual(proof.count("known.parse_slice-found.ensures.slice n ready"), 4)
        self.assertEqual(proof.count("known.parse_expression-found.ensures.expr n"), 3)
        self.assertEqual(proof.count("known.slice_range-found.ensures.bound n"), 3)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)

    def test_tuple_construction_checks_progress_only_for_ordinary_expressions(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.tuples(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertIn("expressions_tuple-returns-then-end-after_first", proof)
        self.assertNotIn("slices_tuple-returns-then-end-after_first", proof)
        self.assertEqual(proof.count("known.repeat_separated-sequence.ensures.items"), 7)
        self.assertEqual(proof.count("known.optional-end.ensures.model"), 4)
        self.assertEqual(proof.count("known.add_list-elts.ensures.model"), 4)
        self.assertEqual(proof.count("known.finish.ensures.model"), 2)
        self.assertEqual(proof.count("known.slices_tuple.ensures.tuple n"), 1)

    def test_star_list_keeps_the_first_hit_unless_a_comma_starts_a_tuple(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.star_lists(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_star_expression.ensures.star"), 6)
        self.assertEqual(proof.count("known.repeat_separated-sequence.ensures.items"), 3)
        self.assertEqual(proof.count("known.optional-end.ensures.model"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)
        self.assertIn("known.star_expressions_body.ensures.stars f", proof)
        single = proof.split("star_expressions_body-returns-then-not-at-clause-stars known =", 1)[1].split("\n\n", 1)[0]
        self.assertNotIn("first_item", single)

    def test_return_and_yield_keep_optional_values_and_expression_statements_require_one(self):
        for name in ("parser/expression", "parser/statement"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.optional_nodes(self.root)
        for name in ("parser/expression", "parser/statement"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_star_expressions-found.ensures.stars f"), 7)
        self.assertEqual(proof.count("known.finish.ensures.model"), 3)
        self.assertEqual(proof.count("known.match-found.branch"), 2)
        self.assertIn("parse_return_stmt-returns-in_err-budget-clause-value_node", proof)
        self.assertIn("expression_statement-returns-else-found-clause-value_node", proof)

    def test_yield_from_and_fallbacks_reuse_the_post_call_state(self):
        for name in ("parser/expression", "parser/statement"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.yield_expressions(self.root)
        for name in ("parser/expression", "parser/statement"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_expression-found.ensures.expr f (ready starts)"), 3)
        self.assertEqual(proof.count("known.yield_from-found.ensures.emission f"), 3)
        self.assertEqual(proof.count("known.yield_value.ensures.value_node f"), 1)
        self.assertEqual(proof.count("known.parse_yield_expr-found.ensures.emission f"), 9)
        self.assertIn("known.parse_star_expressions.ensures.stars f", proof)
        self.assertIn("known.parse_named_expression.ensures.named", proof)

    def test_assert_and_raise_suffixes_only_follow_successful_expressions(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.statement_suffixes(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for child in ("raise_cause", "assert_message"):
            self.assertEqual(proof.count(f"known.{child}-found.ensures.edge"), 2)
        self.assertEqual(proof.count("known.raise_with_exception-found.ensures.suffix"), 4)
        self.assertEqual(proof.count("known.match-found-2.branch"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 3)
        self.assertIn("parse_raise_stmt-returns-then-not-at-clause-suffix", proof)

    def test_expression_lists_retry_after_tuple_misses_before_bare_expression(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.expression_lists(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.expressions_tuple-found.ensures.tuple n"), 5)
        self.assertEqual(proof.count("known.expressions_single-found.ensures.tuple n"), 3)
        self.assertEqual(proof.count("known.parse_expression.ensures.expr n"), 1)
        self.assertEqual(proof.count("known.singleton_seq.ensures.model"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)

    def test_parameter_entry_compares_the_shared_prefix_and_both_depth_steps(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        native_model.parameter_entry(self.root)
        proof = self.lib.read_text()
        body = proof.split("parser-parameter-parameters_body-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
        self.assertIn("known.repeat_param_no_default-plain.ensures.model", body)
        self.assertIn("known.repeat_param_with_default-defaulted.ensures.model", body)
        self.assertIn("known.args.pos, known.args.budget, pos, budget, known.shared_end.ensures.model", body)
        for rule, child in (("params", "parse_parameters"), ("parameters", "parameters_body")):
            prefix = f"parser-parameter-parse_{rule}-returns-clause-model known ="
            entry = proof.split(prefix, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.in_ok-budget.field-0", entry)
            self.assertIn(f"known.{child}.ensures.model", entry)
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_parameter_alternatives_finish_their_own_argument_parts(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        native_model.parameter_parts(self.root)
        proof = self.lib.read_text()
        order = ["slash_no_default", "slash_with_default", "plain", "defaulted", "star"]
        full = proof.split("parser-parameter-parameters_full-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
        offsets = [full.index(f"{name}_parameters") for name in order]
        self.assertEqual(offsets, sorted(offsets))
        for name in order:
            prefix = f"parser-parameter-{name}_parameters-returns-clause-model known ="
            body = proof.split(prefix, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.finish_parameters.ensures.model", body)
            self.assertEqual("known.empty_parts-parts.ensures.model" in body, name == "star")
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_parameter_tail_tries_named_bare_and_double_stars_in_order(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        native_model.parameter_tail(self.root)
        proof = self.lib.read_text()
        body = proof.split("parser-parameter-parse_star_etc-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
        order = [body.index(key) for key in ("model.Annotation-plain-con", "model.Annotation-star-con",
                                             "known.star_without_name-found.ensures", "known.parse_kwds-found.ensures")]
        self.assertEqual(order, sorted(order))
        tail = proof.split("parser-parameter-parameters_tail-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
        self.assertIn("known.repeat_param_with_default-defaulted.ensures.model", tail)
        self.assertIn("known.optional_star_etc-star.ensures.model", tail)
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_bare_star_requires_a_keyword_only_parameter(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        native_model.parameter_star(self.root)
        proof = self.lib.read_text()
        for form in ("with", "without"):
            name = f"parser-parameter-star_{form}_name"
            body = proof.split(f"{name}-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.repeat_param_maybe_default-keywords.ensures.model", body)
            self.assertIn("known.optional_kwds-kwds.ensures.model", body)
            self.assertEqual("known.parse_vararg-found.ensures.model" in body, form == "with")
            self.assertEqual("λ diff." in body, form == "without")
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_slash_uses_the_end_of_each_parameter_group(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        native_model.parameter_slash(self.root)
        proof = self.lib.read_text()
        for form in ("no", "with"):
            name = f"slash_{form}_default"
            body = proof.split(f"parser-parameter-{name}_then-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.repeat_param_no_default-plain.ensures.model", body)
            self.assertEqual("known.repeat_param_with_default-defaulted.ensures.model" in body, form == "with")
            self.assertIn("known.follows.ensures.model", body)
            retry = proof.split(f"parser-parameter-parse_{name}-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn(f"known.{name}_then.ensures.model model.Follow-rpar-con", retry)
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_lambda_slash_requires_progress_in_the_default_group(self):
        path = "src/parser/lambda.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.parameter_slash(self.root, is_lambda=True)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        name = "parser-lambda-slash_with_default_then-returns"
        for path in ("-in_err-plain", "-in_err-defaulted", "-then-not-at", "-then-not-follows", ""):
            body = proof.split(name + path + "-clause-model known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.repeat_param_no_default-plain.ensures.model", body)
            self.assertEqual("known.repeat_param_with_default-defaulted.ensures.model" in body, path != "-in_err-plain")
            self.assertEqual("known.slash_with_default-value.ensures.model" in body, not path)
        self.assertIn("model.Follow-colon-con", proof)
        self.assertNotIn("model.Follow-rpar-con", proof)

    def test_default_runs_distinguish_required_and_optional_values(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.default_runs(self.root)
        proof = self.lib.read_text()
        for form, kind in (("with", "Required"), ("maybe", "Optional")):
            child = f"param_{form}_default"
            name = f"parser-parameter-repeat_{child}"
            loop = invariant.read_text().split(f"{name} = record {{", 1)[1].split("\n}", 1)[0]
            self.assertIn(f"TrackDefaultRun{kind} now.args.source.now", loop)
            self.assertIn(f"defaultrun.Repeat{kind} ", source.read_text())
            for path in ("loop-found-preserved", "returns-in_err-found-clause-model", "returns-clause-model"):
                body = proof.split(f"{name}-{path} known =", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.parse_{child}-found.ensures.model", body)
                self.assertIn(f"_{kind.lower()}_run ", body)
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_whole_contracts_reuse_the_layered_clause_of_the_same_return(self):
        cases = (("expression", "parse_primary", "nested"), ("expression", "parse_bitwise_or", "operand"),
                 ("expression", "parse_expression", "expr"), ("target", "parse_t_primary", "growing"))
        for module in ("expression", "target"):
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.whole_calls(self.root)
        proof = self.lib.read_text()
        for module, name, label in cases:
            for branch in ("", "-in_err-budget"):
                head = f"parser-{module}-{name}-returns{branch}-clause"
                body = proof.split(f"{head}-whole known =", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"({head}-{label} known)", body)

    def test_token_checks_carry_the_extracted_loop_in_their_invariants(self):
        for path in ("src/check.rt", "proofs/Invariants.antt", "proofs/Lib.antt"):
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        runtime = port_runtime.erase("check", (self.root / "src/check.rt").read_text()).split()
        native_model.native_check.string_flags(self.root, native_model.paths)
        native_model.native_check.token_loops(self.root, native_model.paths)
        source = (self.root / "src/check.rt").read_text()
        invariants = (self.root / "proofs/Invariants.antt").read_text()
        proof = self.lib.read_text()
        self.assertEqual(runtime, port_runtime.erase("check", source).split())
        self.assertIn("ensures model { prefixflags.Flags source.now start end result }", source)
        self.assertIn("known.next_text_byte-pos.ensures.exact", proof)
        self.assertIn("ensures flags { result ≡ check_prefix.prefix source.now start end }", source)
        args = "now.source.now now.args.start now.args.end now.pos now.raw now.bytes"
        self.assertIn(f"check_prefix.Walk {args} ×\n      WalkFlags {args};", invariants)

        def prefix_proof(goal):
            head = f"\ncheck-string_prefix-{goal} known ="
            self.assertEqual(proof.count(head), 1)
            return proof.split(head, 1)[1].split("\n\n", 1)[0]

        self.assertIn("check_prefix.begin", prefix_proof("loop-pos-init"))
        self.assertIn("flags_begin", prefix_proof("loop-pos-init"))
        native, linked = prefix_proof("loop-pos-preserved").split("flags_more")
        self.assertIn("check_prefix.more", native)
        self.assertIn("known.loop-pos.invariant.0", native)
        self.assertIn("known.loop-pos.invariant.1", linked)
        self.assertIn("known.loop-pos.invariant.0", prefix_proof("returns-clause-flags"))
        self.assertIn("known.loop-pos.invariant.1", prefix_proof("returns-clause-model"))

        def loop(name, goal):
            head = f"\ncheck-{name}-{goal} known ="
            self.assertEqual(proof.count(head), 1)
            return proof.split(head, 1)[1].split("\n\n", 1)[0]

        for name, word, state, invariant, scan, endings in (
            ("check_mixed_bytes", "mixed", "run", "mixed_check.Walk", "token_scan", ("-in_err-run", "")),
            ("check_conversions", "conversion", "bang", "check_walk.Conversion", "check_walk",
             ("-in_err-bang", "-then-waiting", "")),
        ):
            self.assertIn(f"ensures {word} {{ result ≡ {word}_check.run source.now tokens.now }}", source)
            self.assertIn(f"ensures model {{ {word}loop.Finished source.now tokens.now result }}", source)
            body = invariants.split(f"check-{name} = record {{", 1)[1].split("\n}", 1)[0]
            args = f"now.source.now now.tokens.now now.index now.{state}"
            self.assertIn(f"loop-index = λ now. {invariant} {args} ×\n      Walk{word.title()} {args};", body)
            first = loop(name, "loop-index-init")
            self.assertIn(f"{scan}.begin", first)
            self.assertIn(f"begin_{word}", first)
            native, linked = loop(name, "loop-index-preserved").split(f"more_{word}")
            self.assertIn(f"{scan}.more", native)
            self.assertIn("known.loop-index.invariant.0", native)
            self.assertIn("known.loop-index.invariant.1", linked)
            for branch in endings:
                self.assertIn("known.loop-index.invariant.0", loop(name, f"returns{branch}-clause-{word}"))
                self.assertIn("known.loop-index.invariant.1", loop(name, f"returns{branch}-clause-model"))

    def test_conversion_names_check_one_normalized_letter(self):
        path = "src/check.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_check.conversion_step(self.root, native_model.paths)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("check", original).split(), port_runtime.erase("check", linked).split())
        self.assertIn("conversionstep.Name source.now tok result", linked)
        proof = self.lib.read_text()
        body = proof.split("check-conversion_name_ok-returns-clause-model known = ")[1].split("\n\n")[0]
        self.assertIn("known.conversion_letter-letter.result", body)
        self.assertIn("known.conversion_letter-letter.ensures.model", body)
        self.assertNotIn("check-conversion_name_ok-returns-then-not-all_ascii", proof)

    def test_unicode_certificate_binds_each_page_to_its_extracted_array(self):
        source = (native_model.link.RATTLE / "src/check/unicode.rt").read_text()
        names = ["pages", *(f"page_{i}" for i in range(128))]
        data = {
            name: {"body": f"{name} =\n  Array-make ⦃cα = code⦄ closed-abcd (xs_{name}) size_{name}",
                   "uses": [["closed-abcd", "ml.SeedbedPython.FunsPart001"],
                            ["closed-1234", "ml.Mathlib.Algebra.Group.Nat.Defs"]],
                   "term_uses": [[f"size_{name}", "ml.SeedbedPython.FunsPart002"]]}
            for name in names
        }
        proof = native_unicode.certificate("", source, data)
        self.assertIn("closed-abcd as width, pages", proof)
        self.assertIn("from ml.Mathlib.Algebra.Group.Nat.Defs use closed-1234", proof)
        self.assertIn("size_page_127", proof.splitlines()[0])
        self.assertIn("reveal word_code word (xs_page_127) size_page_127", proof)
        self.assertIn("reveal page_code row (xs_pages) size_pages", proof)
        self.assertIn("read_126 t, read_127 t", proof)
        with self.assertRaisesRegex(ValueError, "128 Unicode name pages"):
            native_unicode.certificate("", source.replace("PAGE_3:", "PAGE_4:"), data)
        with self.assertRaisesRegex(ValueError, "128 words on Unicode name page 0"):
            native_unicode.certificate("", source.replace("= [\n", "= [\n    0,\n", 1), data)
        data["page_7"]["body"] = "page_7 = unexpected"
        with self.assertRaisesRegex(ValueError, "unexpected extracted array for page_7"):
            native_unicode.certificate("", source, data)

    def test_escape_and_digit_checks_cover_every_return_once(self):
        for path in ("src/check.rt", "src/token.rt", "proofs/Invariants.antt"):
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        original = (native_model.link.RATTLE / "proofs/Lib.antt").read_text()
        needs = "from Rattle.seedbed_python.crate.needs use\n"
        scans = original[original.index("pub check-scan_digits-loop-pos-init"):original.index("pub lexer-open-returns")]
        self.lib.write_text(needs + scans)
        check = native_model.native_check
        for step in (check.digit_step, check.digit_loop, check.escape_leaves, native_unicode.unicode_move,
                     native_unicode.unicode_name, check.escape_steps,
                     native_model.native_no_escape.attach, check.string_scans, check.nest_steps, check.escape_loop):
            step(self.root, native_model.paths)
        check.stream_loop(self.root, native_model.paths)
        source = (self.root / "src/check.rt").read_text()
        invariants = (self.root / "proofs/Invariants.antt").read_text()
        proof = self.lib.read_text()
        for contract in ("digitloop.Finished source.now tokens.now", "escapeloop.Finished source.now tokens.now",
                         "neststeps.Token source.now tok nest.old nest.new", "stringescapes.Strung source.now tok",
                         "escapestep.Step source.now at end bytes", "escapestep.Named source.now from end",
                         "unicodename.Name source.now start end", "unicodemove.Move state letter",
                         "unicodemove.Edge index",
                         "hexloop.HexRun source.now from end count",
                         "noescape.Clear source.now start end"):
            self.assertEqual(1, source.count(f"ensures model {{ {contract} result }}"))
        for walk in ("WalkDigits", "WalkLimits", "WalkHex", "WalkUnicode", "WalkClose", "WalkScan", "WalkNest", "WalkClear"):
            self.assertEqual(2, invariants.count(walk))
        self.assertIn("escape_hex.Walk now.source.now now.args.end now.args.from now.args.count now.pos now.offset ×\n"
                      "      WalkHex now.source.now now.args.from now.args.end now.args.count now.pos now.offset;",
                      invariants)
        for role, step in (("init", "begin"), ("preserved", "more")):
            head = f"\ncheck-hex_run-loop-offset-{role} known ="
            self.assertEqual(1, proof.count(head))
            body = proof.split(head, 1)[1].split("\n\n", 1)[0]
            native, linked = body.split(f"hex_{step} known.args.source.now")
            self.assertIn(f"escape_hex.{step} known.args.source.now", native)
            if role == "preserved":
                self.assertIn("known.loop-offset.invariant.3", native)
                self.assertIn("known.loop-offset.invariant.4", linked)
        for branch in ("-then-not-is_hex_digit", ""):
            for label, slot in (("digits", 3), ("model", 4)):
                head = f"\ncheck-hex_run-returns{branch}-clause-{label} known ="
                self.assertEqual(1, proof.count(head))
                body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.loop-offset.invariant.{slot}", body)
        for label in ("edge", "model"):
            head = f"\ncheck-unicode_edge-returns-clause-{label} known ="
            self.assertEqual(1, proof.count(head))
            body = proof.split(head, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.element-pages.is", body)
            self.assertIn("known.element-pages-2.is", body)
        state = "now.source.now now.args.start now.args.end now.pos now.state"
        self.assertIn(f"unicode_edges.Walk {state} ×\n      WalkUnicode {state};", invariants)
        self.assertIn("escape_dispatch.Walk now.source.now now.args.end (now.args.from + 1) now.pos ×\n"
                      "      WalkClose now.source.now (now.args.from + 1) now.args.end now.pos;", invariants)

        def position_loop(function, module, prefix, clause, branches, slot=0):
            for role, step in (("init", "begin"), ("preserved", "more")):
                head = f"\ncheck-{function}-loop-pos-{role} known ="
                self.assertEqual(1, proof.count(head))
                body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                native, linked = body.split(f"{prefix}_{step} known.args.source.now")
                self.assertIn(f"{module}.{step} known.args.source.now", native)
                if role == "preserved":
                    self.assertIn(f"known.loop-pos.invariant.{slot}", native)
                    self.assertIn(f"known.loop-pos.invariant.{slot + 1}", linked)
            for branch in branches:
                for label, index in ((clause, slot), ("model", slot + 1)):
                    head = f"\ncheck-{function}-returns{branch}-clause-{label} known ="
                    self.assertEqual(1, proof.count(head))
                    body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                    self.assertIn(f"known.loop-pos.invariant.{index}", body)

        position_loop("unicode_name", "unicode_edges", "unicode", "name", ("-then-state-eq0", ""))
        position_loop("named_escape", "escape_dispatch", "close", "named", ("",))
        state = "now.source.now now.args.start now.args.end now.pos now.clean"
        self.assertIn(f"escape_range.Walk {state} ×\n      WalkClear {state};", invariants)
        position_loop("no_escape", "escape_range", "clear", "fast", ("",), slot=2)
        self.assertIn("escape_walk.Walk now.source.now now.args.end now.args.bytes now.args.start now.pos ×\n"
                      "      WalkScan now.source.now now.args.start now.args.end now.args.bytes now.pos;", invariants)
        position_loop("scan_escapes", "escape_walk", "slash", "scanned", ("-in-Invalid", ""))
        state = "now.source.now now.tokens.now now.index now.nest"
        self.assertIn(f"escape_traversal.Walk {state} ×\n      WalkNest {state};", invariants)
        self.assertIn("ensures escapes { result ≡ escape_check.run source.now tokens.now }", source)
        for role, step in (("init", "begin"), ("preserved", "more")):
            head = f"\ncheck-check_escapes-loop-index-{role} known ="
            self.assertEqual(1, proof.count(head))
            body = proof.split(head, 1)[1].split("\n\n", 1)[0]
            native, linked = body.split(f"{step}_escapes known.args.source.now")
            self.assertIn(f"escape_traversal.{step} known.args.source.now", native)
            if role == "preserved":
                self.assertIn("known.loop-index.invariant.1", native)
                self.assertIn("known.loop-index.invariant.2", linked)
        for branch in ("-in_err-escape_token", ""):
            for label, slot in (("escapes", 1), ("model", 2)):
                head = f"\ncheck-check_escapes-returns{branch}-clause-{label} known ="
                self.assertEqual(1, proof.count(head))
                body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.loop-index.invariant.{slot}", body)
        self.assertIn("ensures scanned { escape_walk.Outcome source.now end bytes start result }", source)
        self.assertIn("ensures report { result ≡ escape_walk.report found }", source)
        self.assertIn("ensures fast { escape_range.Fast source.now start end result }", source)
        self.assertIn("ensures named { result ≡ escape_dispatch.named source.now end from }", source)
        self.assertIn("ensures step { result ≡ escape_dispatch.step source.now end at bytes }", source)
        self.assertIn("known.unicode_move-state.ensures.model", proof)
        self.assertIn("known.unicode_edge-edge.ensures.model", proof)
        self.assertIn("way.unicode_name.ensures.model", proof)
        for step, count in (("clear_begin", 1), ("clear_more", 1), ("clear_end", 2)):
            self.assertEqual(count, proof.count(f"{step} known.args.source.now"))
        for label in ("fast", "model"):
            self.assertEqual(1, proof.count(f"\ncheck-no_escape-returns-then-sub-lt32-clause-{label} known ="))
        self.assertEqual(2, proof.count("known.no_escape.ensures.model"))
        for label in ("scanned", "model"):
            self.assertEqual(1, proof.count(f"\ncheck-scan_escapes-returns-then-no_escape-clause-{label} known ="))
        self.assertEqual(1, proof.count("known.no_escape.ensures.fast.1"))
        self.assertIn("known.next_text_byte-pos.ensures.exact", proof)
        self.assertIn("way.next_text_byte-pos.ensures.exact", proof)
        for step in ("close_begin", "close_more", "close_end"):
            self.assertEqual(1, proof.count(f"{step} known.args.source.now (known.args.from + 1) known.args.end"))
        for branch in ("-then-byte_at-ne123", ""):
            self.assertEqual(1, proof.count(f"\ncheck-named_escape-returns{branch}-clause-model known ="))
        self.assertIn("check-int_digits_step-returns-then-byte_at-eq48-clause-model known =", proof)
        for branch in check.escape_cases():
            self.assertEqual(1, proof.count(f"\ncheck-escape_step-returns{branch}-clause-model known ="))
        self.assertEqual(3, proof.count("elim miss.matches!in_default.is ["))
        self.assertEqual(1, source.count("ensures model { streamloop.Finished source.now tokens.now result }"))
        self.assertIn("ensures model { streamloop.Retry retry kind depth result }", source)
        for branch in ("-then-depth-gt0", ""):
            self.assertEqual(1, proof.count(f"\ncheck-retry_fields-returns{branch}-clause-model known ="))
        self.assertIn("ensures model { streamneeds.Basic kind run bang result }", source)
        self.assertIn("ensures model { streamneeds.Needs tok run bang result }", source)
        for branch in ("-then-needs_check", "-then-not-matches", ""):
            self.assertEqual(1, proof.count(f"\ncheck-stream_needed-returns{branch}-clause-model known ="))
        self.assertIn("known.stream_needed.ensures.model", proof)
        self.assertIn("known.stream_needed.ensures.digit_limit", proof)
        self.assertIn("check_walk.Stream now.source.now now.tokens.now now.index now.bang now.run now.nest ×\n"
                      "      field_stream.Fast now.source.now now.tokens.now now.index now.nest.depth now.retry ×\n"
                      "      WalkStream now.source.now now.tokens.now now.index now.run now.bang now.nest now.retry;",
                      invariants)
        for role, step in (("init", "begin"), ("preserved", "skip"), ("preserved-2", "more")):
            head = f"\ncheck-check_stream-loop-index-{role} known ="
            self.assertEqual(1, proof.count(head))
            body = proof.split(head, 1)[1].split("\n\n", 1)[0]
            native, linked = body.split(f"{step}_stream known.args.source.now")
            self.assertIn(f"check_walk.stream_{step} known.args.source.now", native)
            field_step = "begin" if role == "init" else "more"
            self.assertIn(f"field_stream.{field_step} known.args.source.now", native)
            if role != "init":
                self.assertIn("known.loop-index.invariant.3", native)
                self.assertIn("known.loop-index.invariant.4", native)
                self.assertIn("known.retry_fields-retry.ensures.retrying", native)
                self.assertIn("known.loop-index.invariant.5", linked)
        for branch in ("-then-no_alias", ""):
            for label, slot in (("conversion", "3.0"), ("mixed", "3.1"), ("escapes", "3.2"), ("model", "5")):
                head = f"\ncheck-check_stream-returns{branch}-clause-{label} known "
                self.assertEqual(1, proof.count(head))
                body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.loop-index.invariant.{slot}", body)
            head = f"\ncheck-check_stream-returns{branch}-clause-fields known "
            self.assertEqual(1, proof.count(head))
            body = proof.split(head, 1)[1].split("\n\n", 1)[0]
            if branch:
                self.assertIn("known.loop-index.invariant.4", body)
                self.assertIn("known.no_alias.ensures.names", body)
            else:
                self.assertIn("known.check_fields.ensures.fields", body)
        self.assertEqual(1, proof.count("skip_stream known.args.source.now"))
        self.assertIn("elim known.if-not-retry.branch", proof)
        self.assertIn("known.no_alias.ensures.model", proof)
        self.assertIn("known.check_fields.ensures.model", proof)
        self.assertNotIn("check-check_stream-returns-then-retry_fields", proof)
        for branch in ("run", "bang", "escape_token", "int_digits_step"):
            self.assertEqual(1, proof.count(f"\ncheck-check_stream-returns-in_err-{branch}-clause-model known ="))
        self.assertIn("role_other known.args.tok.kind", proof)

    def test_token_checks_run_in_order_after_the_stream_refuses(self):
        self.lib.write_text("from Rattle.seedbed_python.crate.needs use\n")
        (self.root / "src/check.rt").write_text((native_model.link.RATTLE / "src/check.rt").read_text())
        native_model.native_check.token_pass(self.root, native_model.paths)
        proof = self.lib.read_text()
        self.assertIn("ensures exact { checkchain.Literals source.now tokens.now result }",
                      (self.root / "src/check.rt").read_text())
        last = proof[proof.index("\ncheck-check_literals-returns-clause-exact known ="):]
        places = [last.index(f"known.{name}.ensures.model") for name in
                  ("check_mixed_bytes", "check_conversions", "check_escapes", "check_int_digits")]
        self.assertEqual(sorted(places), places)

    def test_field_pass_links_the_name_check_and_each_return_after_literals(self):
        for path in ("src/check.rt", "src/token.rt", "proofs/Invariants.antt", "proofs/Lib.antt"):
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        original = (self.root / "src/check.rt").read_text()
        native_check.token_pass(self.root, native_model.paths)
        native_model.native_fields.attach(self.root, native_model.paths)
        native_model.native_ascii_source.attach(self.root, native_model.paths)
        native_model.native_no_alias.attach(self.root, native_model.paths)
        linked = (self.root / "src/check.rt").read_text()
        self.assertEqual(port_runtime.erase("check", original).split(), port_runtime.erase("check", linked).split())
        for contract in ("exact { checkchain.Checked source.now tokens.now result }",
                         "model { asciisource.Ascii source.now start end result }",
                         "model { aliasspan.Clear source.now start end result }",
                         "model { noalias.Clear source.now result }",
                         "model { fieldstep.Step source.now tok fields result }",
                         "model { fieldvisit.Needs source.now tok pending result }",
                         "model { fieldloop.Finished source.now tokens.now result }"):
            self.assertEqual(1, linked.count(f"ensures {contract}"))
        args = "now.source.now now.tokens.now now.index now.fields"
        self.assertIn(f"field_check.Walk {args} ×\n      WalkFields {args};",
                      (self.root / "proofs/Invariants.antt").read_text())
        proof = self.lib.read_text()
        for role, step, linked_step in (("init", "begin", "begin_fields"), ("preserved", "skip", "more_fields"),
                                        ("preserved-2", "more", "more_fields")):
            head = f"\ncheck-check_fields-loop-index-{role} known ="
            self.assertEqual(1, proof.count(head))
            body = proof.split(head, 1)[1].split("\n\n", 1)[0]
            native, model = body.split(f"{linked_step} known.args.source.now")
            self.assertIn(f"field_check.{step} known.args.source.now", native)
            if role != "init":
                self.assertIn("known.loop-index.invariant.1", native)
                self.assertIn("known.loop-index.invariant.2", model)
        for branch in ("-in_err-fields", ""):
            for label, slot in (("fields", 1), ("model", 2)):
                head = f"\ncheck-check_fields-returns{branch}-clause-{label} known ="
                self.assertEqual(1, proof.count(head))
                body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.loop-index.invariant.{slot}", body)
        self.assertEqual(proof.count("known = field_step_model "), 9)
        self.assertEqual(proof.count("known.needs_field.ensures.model"), 3)
        self.assertEqual(proof.count("(skip_field "), 1)
        self.assertEqual(proof.count("(visit_field "), 2)
        self.assertEqual(proof.count("known = end_fields "), 2)
        self.assertEqual(proof.count("known = checked_tokens "), 3)
        self.assertEqual(proof.count("known.check_stream.ensures.model"), 3)
        self.assertIn("ensures tokens { result ≡ field_stream.result source.now tokens.now }", linked)
        for branch in ("-in-Ok", "-in_err-check_literals", ""):
            for label in ("tokens", "exact"):
                self.assertEqual(1, proof.count(f"\ncheck-check_tokens-returns{branch}-clause-{label} known ="))
        invariants = (self.root / "proofs/Invariants.antt").read_text()
        for walk in ("WalkAscii", "WalkAlias", "WalkWindow"):
            self.assertEqual(2, invariants.count(walk))
        for name, exits in (("ascii", 2), ("alias", 3), ("window", 2)):
            for step, count in (("begin", 1), ("more", 1), ("end", exits)):
                self.assertEqual(count, proof.count(f"{name}_{step} known.args.source.now"))
        for function, index, name, slot, step in (
            ("ascii_span", "pos", "ascii", 2, "next"),
            ("no_alias_span", "pos", "alias", 3, "extend"),
            ("no_alias", "start", "window", 2, "join"),
        ):
            prefix = f"\ncheck-{function}-loop-{index}"
            for role, linked_step in (("init", "begin"), ("preserved", "more")):
                head = f"{prefix}-{role} known ="
                self.assertEqual(1, proof.count(head))
                body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                native, linked_step_body = body.split(f"{name}_{linked_step} known.args.source.now")
                self.assertIn("plain_source.", native)
                if role == "preserved":
                    self.assertIn(f"plain_source.{step} known.args.source.now", native)
                    self.assertIn(f"known.loop-{index}.invariant.{slot - 1}", native)
                    self.assertIn(f"known.loop-{index}.invariant.{slot}", linked_step_body)
            body = proof.split(f"\ncheck-{function}-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn(f"known.loop-{index}.invariant.{slot}", body)
        self.assertIn("known.constant_name.ensures.model", proof)
        self.assertIn("known.check_fields.ensures.model", proof)

    def test_future_import_checks_follow_the_module_prefix(self):
        for path in ("src/check.rt", "proofs/Invariants.antt", "proofs/Lib.antt"):
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        original = (self.root / "src/check.rt").read_text()
        check = native_model.native_check
        for step in (check.future_names, check.tree_views, check.alias_checks, check.future_step, check.future_scan):
            step(self.root, native_model.paths)
        source = (self.root / "src/check.rt").read_text()
        self.assertEqual(port_runtime.erase("check", original).split(), port_runtime.erase("check", source).split())
        for contract in ("model { futurewords.FromFuture source.now «module» level result }",
                         "model { futurename.Normalized source.now name result }",
                         "model { futurewords.Spelled source.now name feature result }",
                         "model { futurewords.Matched source.now name feature result }",
                         "model { futurewords.Permitted source.now name result }",
                         "model { treereads.Prefixed arena.now body result }",
                         "model { aliasloop.Aliases source.now arena.now names result }",
                         "model { futurescan.Scanned source.now arena.now body from result }",
                         "exact { futurescan.Future source.now arena.now result }"):
            self.assertEqual(1, source.count(f"ensures {contract}"))
        invariants = (self.root / "proofs/Invariants.antt").read_text()
        self.assertEqual(2, invariants.count("WalkAliases"))
        self.assertEqual(2, invariants.count("WalkName"))
        self.assertEqual(2, invariants.count("WalkFuture"))
        args = "now.source.now now.args.name now.pos now.text"
        self.assertIn(f"future_buffer.Walk {args} ×\n      WalkName {args};", invariants)
        aliases = "now.source.now now.arena.now now.names now.offset"
        self.assertIn(f"future_imports.Names {aliases} ×\n      WalkAliases {aliases};", invariants)
        statements = "now.source.now now.arena.now now.body now.args.from now.index now.more"
        self.assertIn(f"future_imports.Body {statements} ×\n      WalkFuture {statements};", invariants)
        proof = self.lib.read_text()
        for function, index, walk, action, failure, clause, call in (
            ("check_aliases", "offset", "aliases", "skip", "check_alias", "names", "check_alias"),
            ("scan_future_imports", "more", "scan_future", "missing", "more", "future", "future_import_step-more"),
        ):
            for role, step in (("init", "begin"), ("preserved", "more")):
                head = f"\ncheck-{function}-loop-{index}-{role} known ="
                self.assertEqual(1, proof.count(head))
                body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                native, linked = body.split(f"{step}_{walk} known.args.source.now")
                if role == "preserved":
                    self.assertIn(f"known.loop-{index}.invariant.0", native)
                    self.assertIn("future_imports.advance", native)
                    self.assertIn(f"future_imports.{action}", native)
                    self.assertIn(f"known.loop-{index}.invariant.1", linked)
                    self.assertIn(f"way.{call}.ensures.model", linked)
            for branch in (f"-in_err-{failure}", ""):
                for label, slot in ((clause, 0), ("model", 1)):
                    head = f"\ncheck-{function}-returns{branch}-clause-{label} known ="
                    self.assertEqual(1, proof.count(head))
                    body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                    self.assertIn(f"known.loop-{index}.invariant.{slot}", body)
        for role, step in (("init", "begin"), ("preserved", "more")):
            head = f"\ncheck-future_name-loop-pos-{role} known ="
            self.assertEqual(1, proof.count(head))
            body = proof.split(head, 1)[1].split("\n\n", 1)[0]
            native, linked = body.split(f"{step}_name known.args.source.now")
            self.assertIn(f"future_buffer.{step} known.args.source.now", native)
            if role == "preserved":
                self.assertIn("known.loop-pos.invariant.1", native)
                self.assertIn("known.future_letter-letter.ensures.exact", native)
                self.assertIn("known.loop-pos.invariant.2", linked)
                self.assertIn("known.future_letter-letter.ensures.model", linked)
        for branch in ("-then-len-ge16", ""):
            for label, slot in (("normalized", 1), ("model", 2)):
                head = f"\ncheck-future_name-returns{branch}-clause-{label} known ="
                self.assertEqual(1, proof.count(head))
                body = proof.split(head, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.loop-pos.invariant.{slot}", body)
        for goal in ("check_aliases-returns-in_err-check_alias-clause-model",
                     "future_name-loop-pos-preserved", "future_name-returns-then-len-ge16-clause-model",
                     "future_matches-returns-then-all_ascii-clause-model", "future_matches-returns-clause-model",
                     "future_import_step-returns-then-not-is_future_module-clause-model",
                     "scan_future_imports-loop-more-preserved", "scan_future_imports-returns-in_err-more-clause-model",
                     "check_future_imports-returns-clause-exact"):
            self.assertEqual(1, proof.count(f"\ncheck-{goal} known ="))

    def test_complex_literal_checks_visit_every_marked_node(self):
        for path in ("src/check.rt", "proofs/Invariants.antt", "proofs/Lib.antt"):
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        original = (self.root / "src/check.rt").read_text()
        original_proof = self.lib.read_text()
        check = native_model.native_check
        for step in (check.complex_values, check.mark_steps, check.visit_steps, check.mark_loops):
            step(self.root, native_model.paths)
        source = (self.root / "src/check.rt").read_text()
        self.assertEqual(port_runtime.erase("check", original).split(), port_runtime.erase("check", source).split())
        for contract in ("model { complexvalue.ComplexAt source.now arena.now id result }",
                         "keys { result ≡ pattern_keys.result source.now arena.now keys }",
                         "model { visitops.Keys source.now arena.now keys result }",
                         "touched { node_marks.Adds marks.old marks.new [ id ] }",
                         "touched { node_marks.Adds marks.old marks.new (node_marks.optional id) }",
                         "touched { node_marks.Listed arena.now list marks.old marks.new }",
                         "touched { node_marks.Adds marks.old marks.new (children.module_ids arena.now module.now) }",
                         "touched { node_marks.Adds marks.old marks.new (children.branches arena.now body orelse) }",
                         "touched { node_marks.Adds marks.old marks.new (children.statement arena.now stmt.now) }",
                         "touched { node_marks.Adds marks.old marks.new (children.arm arena.now case.now) }",
                         "touched { node_marks.Adds marks.old marks.new (children.handler arena.now handler.now) }",
                         "model { markops.Listed arena.now list marks.old marks.new }",
                         "model { visitops.Statement arena.now stmt.now marks.old marks.new }",
                         "model { visitops.PatternAt source.now arena.now pattern.now marks.old marks.new result }",
                         "model { markscan.GrowAt source.now arena.now marks.old marks.new result }",
                         "exact { complexparts.Complex source.now arena.now result }"):
            self.assertEqual(1, source.count(f"ensures {contract}"))
        invariants = (self.root / "proofs/Invariants.antt").read_text()
        for walk in ("WalkKeysAt", "WalkMarksAt", "WalkFreshMarks", "WalkScanAt", "WalkGrowAt", "WalkPatternsAt"):
            self.assertEqual(2, invariants.count(walk))
        args = "now.source.now now.arena.now now.keys now.offset"
        self.assertIn(f"pattern_keys.Keys {args} ×\n      WalkKeysAt {args};", invariants)
        args = "now.arena.now now.list now.args.marks.old now.offset now.marks.old"
        self.assertIn(f"node_marks.Walk {args} ×\n      WalkMarksAt {args};", invariants)
        proof = self.lib.read_text()

        def goal_body(name, text=proof):
            head = f"\ncheck-{name} known ="
            self.assertEqual(1, text.count(head), name)
            return text.split(head, 1)[1].split("\n\n", 1)[0]

        for function, lemma in (
            ("mark", "node_marks.one"), ("mark_optional", "node_marks.same"),
            ("mark_module", "node_marks.same"), ("mark_branches", "mark_children.both"),
            ("mark_statement", "mark_children.four"), ("mark_case", "mark_children.case_body"),
        ):
            name = f"{function}-returns-clause-touched"
            body = goal_body(name)
            self.assertIn(lemma, body)
            self.assertEqual(goal_body(name, original_proof), body)
            self.assertTrue(goal_body(f"{function}-returns-clause-model").strip())

        for function in ("visit_pattern", "visit_kind", "visit_marked"):
            name = f"{function}-returns-clause-visited"
            self.assertEqual(goal_body(name, original_proof), goal_body(name))
            self.assertTrue(goal_body(f"{function}-returns-clause-model").strip())
        self.assertIn("mark_children.both", goal_body("visit_pattern-returns-clause-visited"))
        self.assertEqual(3, source.count("ensures visited {"))

        for function, walk, module, advance, call, slot in (
            ("check_complex_keys", "keys", "arena_scan", "advance", "check_complex_value", 0),
            ("mark_list", "marks", "node_marks", "step", "mark", 1),
        ):
            first = "source" if walk == "keys" else "arena"
            init = goal_body(f"{function}-loop-offset-init")
            native, linked = init.split(f"begin_{walk} known.args.{first}.now")
            self.assertIn(f"{module}.begin", native)
            more = goal_body(f"{function}-loop-offset-preserved")
            native, linked = more.split(f"more_{walk} known.args.{first}.now")
            self.assertIn(f"known.loop-offset.invariant.{slot}", native)
            self.assertIn(f"{module}.{advance}", native)
            self.assertIn(f"{module}.skip", native)
            self.assertIn(f"known.loop-offset.invariant.{slot + 1}", linked)
            self.assertIn(f"way.{call}.ensures.model", linked)
        for branch in ("-in_err-check_complex_value", ""):
            for label, slot in (("keys", 0), ("model", 1)):
                body = goal_body(f"check_complex_keys-returns{branch}-clause-{label}")
                self.assertIn(f"known.loop-offset.invariant.{slot}", body)
        self.assertIn("way.check_complex_keys.ensures.model", proof)
        for label, slot in (("touched", 1), ("model", 2)):
            body = goal_body(f"mark_list-returns-clause-{label}")
            self.assertIn(f"known.loop-offset.invariant.{slot}", body)
        args = "now.source.now now.arena.now now.args.marks.old now.index now.marks.old"
        self.assertIn(f"pattern_scan.Walk {args} ×\n      WalkScanAt {args};", invariants)
        self.assertIn("ensures scanned { pattern_scan.Pass source.now arena.now marks.old marks.new result }", source)
        init = goal_body("scan_marked-loop-index-init")
        self.assertIn("pattern_scan.begin", init)
        self.assertIn("begin_scan_marks", init)
        more = goal_body("scan_marked-loop-index-preserved")
        native, linked = more.split("more_scan_marks known.args.source.now")
        self.assertIn("pattern_scan.more", native)
        self.assertIn("pattern_scan.skip", native)
        self.assertIn("known.loop-index.invariant.2", native)
        self.assertIn("way.visit_marked.ensures.visited", native)
        self.assertIn("skip_scan_marks", linked)
        self.assertEqual(2, linked.count("known.loop-index.invariant.3"))
        self.assertIn("way.visit_marked.ensures.model", linked)
        for branch in ("-in_err-visit_marked", ""):
            for label, slot in (("scanned", 2), ("model", 3)):
                body = goal_body(f"scan_marked-returns{branch}-clause-{label}")
                self.assertIn(f"known.loop-index.invariant.{slot}", body)
        args = "now.source.now now.arena.now now.args.marks.old now.marks.old"
        self.assertIn(f"pattern_grow.Walk {args} now.changed ×\n      WalkGrowAt {args} now.before now.changed;", invariants)
        self.assertIn("ensures passes { pattern_grow.Run source.now arena.now marks.old marks.new result }", source)
        init = goal_body("grow_marks-loop-changed-init")
        self.assertIn("pattern_grow.begin", init)
        self.assertIn("begin_grow", init)
        more = goal_body("grow_marks-loop-changed-preserved")
        native, linked = more.split("more_grow known.args.source.now")
        self.assertIn("pattern_grow.more", native)
        self.assertIn("known.loop-changed.invariant.3", native)
        self.assertIn("known.scan_marked.ensures.scanned", native)
        self.assertIn("known.loop-changed.invariant.4", linked)
        self.assertIn("known.scan_marked.ensures.model", linked)
        for branch in ("-in_err-scan_marked", ""):
            for label, slot in (("passes", 3), ("model", 4)):
                body = goal_body(f"grow_marks-returns{branch}-clause-{label}")
                self.assertIn(f"known.loop-changed.invariant.{slot}", body)
        for goal in ("mark_statement-returns-clause-model", "visit_kind-returns-in-Pattern-clause-model",
                     "scan_marked-returns-in_err-visit_marked-clause-model", "grow_marks-loop-changed-preserved",
                     "has_pattern-returns-in-Pattern-clause-model",
                     "check_complex_parts-returns-then-root-len-clause-exact",
                     "check_complex_parts-returns-clause-exact"):
            self.assertEqual(1, proof.count(f"\ncheck-{goal} known ="))
        for variant in ("Try", "TryStar", "FunctionDef", "AsyncFor", "Match", "Continue"):
            self.assertEqual(1, goal_body("mark_statement-returns-clause-model").count(f".in-{variant}.is"))

    def test_whole_check_covers_every_refusal_in_order(self):
        path = "src/check.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        self.lib.write_text("from Rattle.seedbed_python.crate.needs use\n")
        native_model.native_check.whole_check(self.root, native_model.paths)
        source = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("check", original).split(), port_runtime.erase("check", source).split())
        for contract in ("exact { wholecheck.Whole source.now tokens.now arena.now scan result }",
                         "exact { wholecheck.Alone source.now tokens.now arena.now result }",
                         "exact { wholecheck.Outcome source.now tokens.now result }"):
            self.assertEqual(1, source.count(f"ensures {contract}"))
        proof = self.lib.read_text()
        for goal in ("check_parsed-returns-in_err-check_tokens", "check_parsed-returns-in_err-check_future_imports",
                     "check_parsed-returns", "check-returns", "parse_checked-returns-in_err-arena",
                     "parse_checked-returns-in_err-check_parsed", "parse_checked-returns"):
            self.assertEqual(1, proof.count(f"\ncheck-{goal}-clause-exact known ="))
        self.assertEqual(2, source.count("ensures exact { wholecheck.Outcome source.now tokens result }"))
        for branch in ("-in_err-arena", "-in_err-checked", "-in_err-check_future_imports",
                       "-in_err-check_complex_parts", ""):
            goal = f"check-parse_checked_reusing-returns{branch}-clause-exact"
            self.assertEqual(1, proof.count(f"\n{goal} known ="))
        self.assertIn("known.parse_owned-arena.ensures.whole", proof)
        self.assertIn("known.check_tokens-checked.ensures.exact", proof)

    def test_tokenizer_output_reaches_the_ported_theorems(self):
        for path in ("src/check.rt", "src/parser.rt"):
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        self.lib.write_text("from Rattle.seedbed_python.crate.needs use\n")
        native_model.native_check.whole_correct(self.root, native_model.paths)
        for path, model in (("src/check.rt", "Correct"), ("src/parser.rt", "Parsed")):
            clause = f"ensures correct {{ wholecorrect.{model} source.now tokens.now result }}"
            self.assertEqual(1, (self.root / path).read_text().count(clause))
        proof = self.lib.read_text()
        self.assertEqual(9, proof.count(" = whole_correct "))
        self.assertEqual(2, proof.count(" = whole_parsed "))

    def test_lambda_parameters_descend_before_trying_the_alternatives_in_order(self):
        path = "src/parser/lambda.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        (self.root / "specs").mkdir()
        native_model.parameter_star(self.root, is_lambda=True)
        native_model.parameter_tail(self.root, is_lambda=True)
        native_model.parameter_parts(self.root, is_lambda=True)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        for module in ("LambdaTail", "LambdaParts"):
            text = (self.root / f"specs/{module}.antt").read_text()
            self.assertNotIn("parser-parameter-", text)
            self.assertNotIn("FunsPart022", text)
        proof = self.lib.read_text()

        def body(name):
            return proof.split(f"parser-lambda-{name}-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]

        star = body("parse_lambda_star_etc")
        offsets = [star.index(f"known.{name}-found.ensures") for name in
                   ("star_with_name", "star_without_name", "parse_lambda_kwds")]
        self.assertEqual(offsets, sorted(offsets))
        full = body("parse_lambda_parameters")
        self.assertIn("known.in_ok-budget.field-0", full)
        offsets = [full.index(f"known.{name}_parameters") for name in
                   ("slash_no_default", "slash_with_default", "plain", "defaulted", "star")]
        self.assertEqual(offsets, sorted(offsets))
        self.assertIn("known.parse_lambda_parameters.ensures.model", body("parse_lambda_params"))

    def test_lambda_default_loops_use_their_own_pair_sequences_and_entry_equations(self):
        path = "src/parser/lambda.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        (self.root / "specs").mkdir()
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.lambda_runs(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        model = (self.root / "specs/LambdaRun.antt").read_text()
        self.assertIn("rt.parser-lambda-PairSequence", model)
        self.assertNotIn("parser-parameter-", model)
        proof = self.lib.read_text()
        for form, kind in (("with", "Required"), ("maybe", "Optional")):
            child = f"param_{form}_default"
            name = f"parser-lambda-repeat_{child}"
            self.assertIn(f"lambda-repeat-{child}-eq_def as {form}_start", model)
            self.assertIn(f"{form}_start src s d q j", model)
            self.assertIn(f"TrackLambdaRun{kind} now.args.source.now", inv.read_text())
            self.assertIn(f"lambdarun.Repeat{kind} ", linked)
            for path in ("loop-found-preserved", "returns-in_err-found-clause-model", "returns-clause-model"):
                body = proof.split(f"{name}-{path} known =", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.parse_lambda_{child}-found.ensures.model", body)
                self.assertIn(f"_lambda_{kind.lower()}_run ", body)

    def test_parameter_run_tracks_the_plain_call_at_each_advancing_end(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.parameter_run(self.root)
        name = "parser-parameter-repeat_param_no_default"
        loop = invariant.read_text().split(f"{name} = record {{", 1)[1].split("\n}", 1)[0]
        self.assertIn("TrackParameterRun now.args.source.now now.args.state.old now.args.budget now.args.sequence", loop)
        self.assertIn("18446744073709551616 - now.sequence.end", loop)
        proof = self.lib.read_text()
        for path, key in (("loop-found-preserved", "known.borrow-push.new"),
                          ("returns-in_err-found-clause-model", "known.in_err-found.is"),
                          ("returns-clause-model", "known.after-match-found-2.branch")):
            body = proof.split(f"{name}-{path} known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_param_no_default-found.ensures.model", body)
            self.assertIn(key, body)
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_defaulted_parameter_builds_the_pair_only_after_the_follow_test(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        native_model.parameter_defaults(self.root)
        proof = self.lib.read_text()
        for rule, suffix in (("param_default_then", "with_default"), ("param_maybe_default_then", "maybe_default")):
            for i, path in enumerate(("-in_err-found", "-else-found", "-in_err-found-2", "-else-found-2",
                                      "-then-not-follows", "")):
                key = f"parser-parameter-{rule}-returns{path}-clause-model known ="
                if i == 3 and suffix == "maybe_default":
                    self.assertNotIn(key, proof)
                    continue
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual("known.parse_default-found.ensures.edge" in body, i >= 2)
                self.assertEqual("known.follows.ensures.model" in body, i >= 4)
                self.assertEqual("known.name_default_pair" in body, not path)
            key = f"parser-parameter-parse_param_{suffix}-returns-clause-model known ="
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("Follow-comma-con", body)
            self.assertIn("Follow-rpar-con", body)
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_lambda_defaults_use_the_plain_name_and_leave_the_colon(self):
        path = "src/parser/lambda.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.parameter_defaults(self.root, is_lambda=True)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for rule, suffix in (("param_default_then", "with_default"), ("param_maybe_default_then", "maybe_default")):
            prefix = f"parser-lambda-{rule}-returns"
            missing = prefix + "-else-found-2-clause-model known ="
            self.assertEqual(missing in proof, suffix == "with_default")
            for path in ("-in_err-found", "-in_err-found-2", "-then-not-follows", ""):
                body = proof.split(f"{prefix}{path}-clause-model known =", 1)[1].split("\n\n", 1)[0]
                self.assertIn("known.parse_lambda_param-found.ensures.model", body)
                self.assertEqual("known.parse_default-found.ensures.edge" in body, path != "-in_err-found")
                self.assertEqual("known.name_default_pair" in body, not path)
            key = f"parser-lambda-parse_lambda_param_{suffix}-returns-clause-model known ="
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("lambda-Follow-comma-con", body)
            self.assertIn("Follow-colon-con", body)

    def test_following_comma_consumes_one_token_and_rpar_is_left_to_the_function(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        native_model.parameter_follow(self.root)
        proof = self.lib.read_text()
        self.assertIn("way.in-Rpar.is", proof)
        for child, suffix in (("param_then", ""), ("star_param_then", "_star_annotation")):
            for i, path in enumerate(("-in_err-found", "-else-found", "-then-not-follows", "")):
                key = f"parser-parameter-{child}-returns{path}-clause-model known ="
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.parse_param{suffix}-found.ensures.model", body)
                self.assertEqual("known.follows.ensures.model" in body, i >= 2)
            for path in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
                key = f"parser-parameter-parse_param_no_default{suffix}-returns{path}-clause-model known ="
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual("Follow-comma-con" in body, path != "-in_err-budget")
                self.assertEqual("Follow-rpar-con" in body, not path)
        self.assertIn("known.parse_param_no_default.ensures.model", proof)
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_parameter_name_requires_a_star_annotation_only_on_the_star_path(self):
        source = self.root / "src/parser/parameter.rt"
        original = (native_model.link.RATTLE / "src/parser/parameter.rt").read_text()
        source.write_text(original)
        native_model.parameter_names(self.root)
        proof = self.lib.read_text()
        for rule, child, model in (("parse_param", "parse_annotation", "parameter_name_model"),
                                   ("parse_param_star_annotation", "parse_star_annotation", "star_annotation_model")):
            for path in ("-in_err-budget", "-then-not-at", "-in_err-found", "-else-found", ""):
                key = f"{rule}-returns{path}-clause-model known = {model}"
                if path == "-else-found" and rule == "parse_param":
                    self.assertNotIn(key, proof)
                    continue
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                called = path not in ("-in_err-budget", "-then-not-at")
                self.assertEqual(f"known.{child}-found.ensures.edge" in body, called)
                self.assertEqual("known.add_annotated_arg.ensures.model" in body, not path)
                self.assertEqual("known.match-found.branch" in body, not path and rule == "parse_param")
        self.assertEqual(port_runtime.erase("parser/parameter", original).split(),
                         port_runtime.erase("parser/parameter", source.read_text()).split())

    def test_function_header_tracks_async_start_name_and_type_parameters(self):
        source = self.root / "src/parser/definition.rt"
        original = (native_model.link.RATTLE / "src/parser/definition.rt").read_text()
        source.write_text(original)
        native_model.function_header(self.root)
        proof = self.lib.read_text()
        prefix = "parser-definition-function_with_decorators-returns"
        for path in ("-then-not-at", "-in_err-found", ""):
            body = proof.split(f"{prefix}{path}-clause-action known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.if-is_async.branch", body)
            self.assertEqual("known.parse_type_params-found.ensures.parameters" in body, path != "-then-not-at")
            self.assertEqual("known.function_parameters.ensures.action level" in body, not path)
            self.assertEqual("known.element-value.is" in body, not path)
        self.assertEqual(port_runtime.erase("parser/definition", original).split(),
                         port_runtime.erase("parser/definition", source.read_text()).split())

    def test_function_parameters_keep_the_empty_position_and_require_both_parentheses(self):
        source = self.root / "src/parser/definition.rt"
        original = (native_model.link.RATTLE / "src/parser/definition.rt").read_text()
        source.write_text(original)
        native_model.function_parameters(self.root)
        proof = self.lib.read_text()
        prefix = "parser-definition-function_parameters-returns"
        for path in ("-then-not-at", "-in_err-found", "-then-not-at-2", ""):
            body = proof.split(f"{prefix}{path}-clause-action known =", 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_params-found.ensures.model" in body, path != "-then-not-at")
            self.assertEqual("known.function_tail.ensures.action level" in body, not path)
            self.assertEqual("eq dec start args" in body, not path)
        self.assertEqual(port_runtime.erase("parser/definition", original).split(),
                         port_runtime.erase("parser/definition", source.read_text()).split())

    def test_function_tail_stops_before_the_block_on_a_missing_colon_or_type_comment_error(self):
        source = self.root / "src/parser/definition.rt"
        original = (native_model.link.RATTLE / "src/parser/definition.rt").read_text()
        source.write_text(original)
        native_model.function_tail(self.root)
        proof = self.lib.read_text()
        paths = ("-in_err-found", "-then-not-at", "-in_err-found-2", "-in_err-found-3", "-else-found", "")
        for i, path in enumerate(paths):
            key = f"function_tail-returns{path}-clause-action known = λ level. function_tail_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.function_returns-found.ensures.edge", body)
            self.assertEqual("known.parse_func_type_comment-found.ensures.model" in body, i >= 2)
            self.assertEqual("known.parse_block-found.ensures.action level" in body, i >= 3)
            self.assertEqual("known.finish_function.ensures.model" in body, not path)
        self.assertEqual(port_runtime.erase("parser/definition", original).split(),
                         port_runtime.erase("parser/definition", source.read_text()).split())

    def test_function_finish_resolves_parameters_before_writing_three_lists(self):
        source = self.root / "src/parser/definition.rt"
        original = (native_model.link.RATTLE / "src/parser/definition.rt").read_text()
        source.write_text(original)
        native_model.function_finish(self.root)
        proof = self.lib.read_text()
        for i, path in enumerate(("-in_err-args", "-in_err-body", "-in_err-decorator_list", "-in_err-type_params", "")):
            key = f"finish_function-returns{path}-clause-model known = finish_function_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("empty_arguments-args.ensures.model", body)
            self.assertEqual("known.match-params.branch" in body, i > 0)
            self.assertEqual(body.count("change_list "), min(i, 3))
            self.assertEqual("known.if-is_async.branch" in body, not path)
            self.assertEqual(body.count("known.finish_solid.ensures.model"), 0 if path else 2)
        self.assertEqual(port_runtime.erase("parser/definition", original).split(),
                         port_runtime.erase("parser/definition", source.read_text()).split())

    def test_definitions_retry_raw_only_when_the_decorators_miss(self):
        source = self.root / "src/parser/definition.rt"
        original = (native_model.link.RATTLE / "src/parser/definition.rt").read_text()
        source.write_text(original)
        native_model.definitions(self.root)
        proof = self.lib.read_text()
        for kind in ("class", "function"):
            for path in ("-in_err-budget", "-in_err-found", "-else-found", "-in_err-budget-2", ""):
                key = f"parse_{kind}_def-returns{path}-clause-action known = λ level. {kind}_def_model"
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual("known.parse_decorators-found.ensures.action" in body, path != "-in_err-budget")
                self.assertEqual(f"known.parse_{kind}_def_raw.ensures.action level" in body, path == "-else-found")
                self.assertEqual(f"known.{kind}_with_decorators.ensures.action level" in body, not path)
                self.assertEqual("definitions.borrowed x" in body, not path)
        self.assertIn("definitions.blank", proof)
        self.assertEqual(port_runtime.erase("parser/definition", original).split(),
                         port_runtime.erase("parser/definition", source.read_text()).split())

    def test_class_header_preserves_the_name_and_decorators_through_both_optional_parses(self):
        source = self.root / "src/parser/definition.rt"
        original = (native_model.link.RATTLE / "src/parser/definition.rt").read_text()
        source.write_text(original)
        native_model.class_header(self.root)
        proof = self.lib.read_text()
        paths = ("-then-not-at", "-in_err-found", "-in_err-found-2", "-then-not-at-2", "-in_err-found-3",
                 "-else-found", "")
        for i, path in enumerate(paths):
            key = f"class_with_decorators-returns{path}-clause-action known = λ level. class_header_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_type_params-found.ensures.parameters" in body, i >= 1)
            self.assertEqual("known.class_arguments-found.ensures.model f" in body, i >= 2)
            self.assertEqual("known.parse_block-found.ensures.action level" in body, i >= 4)
            self.assertEqual("known.finish_class.ensures.model" in body, not path)
        self.assertEqual(port_runtime.erase("parser/definition", original).split(),
                         port_runtime.erase("parser/definition", source.read_text()).split())

    def test_class_bases_use_the_optional_argument_result_before_consuming_rpar(self):
        source = self.root / "src/parser/definition.rt"
        original = (native_model.link.RATTLE / "src/parser/definition.rt").read_text()
        source.write_text(original)
        native_model.class_arguments(self.root)
        proof = self.lib.read_text()
        for i, path in enumerate(("-then-not-at", "-in_err-found", "-then-not-at-2", "")):
            key = f"class_arguments-returns{path}-clause-model known = class_arguments_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_arguments-found.ensures.model f" in body, i >= 1)
            self.assertEqual("known.match-found.branch" in body, i >= 2)
            self.assertEqual("known.class_arguments_of.ensures.model" in body, not path)
        self.assertEqual(port_runtime.erase("parser/definition", original).split(),
                         port_runtime.erase("parser/definition", source.read_text()).split())

    def test_call_arguments_skip_empty_lists_and_require_a_closing_parenthesis(self):
        source = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        source.write_text(original)
        native_model.call_arguments(self.root)
        proof = self.lib.read_text()
        for i, path in enumerate(("-then-at", "-in_err-budget", "-in_err-found", "-else-found", "-then-not-at", "")):
            key = f"parse_arguments-returns{path}-clause-model known = call_arguments_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_args-found.ensures.model f" in body, i >= 2)
            self.assertEqual("known.optional-end.ensures.model" in body, i >= 4)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", source.read_text()).split())

    def test_positional_arguments_append_starred_values_and_keep_keyword_nodes_separate(self):
        source = self.root / "src/parser/argument.rt"
        original = (native_model.link.RATTLE / "src/parser/argument.rt").read_text()
        source.write_text(original)
        native_model.positional_arguments(self.root)
        proof = self.lib.read_text()
        for i, path in enumerate(("-in_err-found", "-else-found", "-in_err-sequence", "-in_err-found-2", "")):
            key = f"positional_arguments-returns{path}-clause-model known = positional_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.argument_item-found.ensures.argument f", body)
            self.assertEqual("known.first_item.ensures.model" in body, i >= 2)
            self.assertEqual("known.repeat_separated-sequence.ensures.items arg_tag refl arg_items f" in body, i >= 2)
            self.assertEqual("known.trailing_keywords-found.ensures.model f" in body, i >= 3)
            self.assertEqual("way.seq_extend.ensures.model" in body, not path)
            self.assertEqual("way.matched-in-None.ensures.value" in body, not path)
        for path in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
            key = f"parse_args-returns{path}-clause-model known = parse_args_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.positional_arguments-found.ensures.model f" in body, path != "-in_err-budget")
            self.assertEqual("known.parse_kwargs.ensures.model f" in body, not path)
        self.assertEqual(port_runtime.erase("parser/argument", original).split(),
                         port_runtime.erase("parser/argument", source.read_text()).split())

    def test_keyword_choice_restarts_on_miss_and_extends_on_hit(self):
        source = self.root / "src/parser/argument.rt"
        original = (native_model.link.RATTLE / "src/parser/argument.rt").read_text()
        source.write_text(original)
        native_model.keyword_choice(self.root)
        proof = self.lib.read_text()
        for path in ("-in_err-found", "-else-found", ""):
            key = f"starred_then_double_starred-returns{path}-clause-model known = keyword_groups_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.keyword_gather-found.ensures.model first_group refl f", body)
            self.assertEqual("known.keywords_only.ensures.model second_group refl f" in body, path == "-else-found")
            self.assertEqual("known.double_starred_after.ensures.model f" in body, not path)
        for rule, child, stop in (("parse_kwargs", "starred_then_double_starred", "-in_err-budget"),
                                  ("trailing_keywords", "parse_kwargs", "-then-not-at")):
            for path in (stop, ""):
                key = f"parser-argument-{rule}-returns{path}-clause-model known = "
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual(f"known.{child}.ensures.model f" in body, not path)
        self.assertEqual(port_runtime.erase("parser/argument", original).split(),
                         port_runtime.erase("parser/argument", source.read_text()).split())

    def test_double_starred_after_keeps_first_lists_and_cursor_until_a_hit(self):
        source = self.root / "src/parser/argument.rt"
        original = (native_model.link.RATTLE / "src/parser/argument.rt").read_text()
        source.write_text(original)
        native_model.keyword_tail(self.root)
        proof = self.lib.read_text()
        for path in ("-then-not-at", "-in_err-found", "-else-found", ""):
            key = f"double_starred_after-returns{path}-clause-model known = double_after_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.keyword_gather-found.ensures.model double_tag refl f" in body, path != "-then-not-at")
            self.assertEqual("known.matched.ensures.value" in body, path == "-then-not-at")
            self.assertEqual("known.matched-else-found.ensures.value" in body, path == "-else-found")
            for name in ("starred", "keywords"):
                self.assertEqual(f"known.seq_extend-{name}.ensures.model" in body, not path)
            self.assertEqual("known.matched-2.ensures.value" in body, not path)
        self.assertEqual(port_runtime.erase("parser/argument", original).split(),
                         port_runtime.erase("parser/argument", source.read_text()).split())

    def test_keyword_gather_seeds_both_lists_only_after_the_first_item(self):
        source = self.root / "src/parser/argument.rt"
        original = (native_model.link.RATTLE / "src/parser/argument.rt").read_text()
        source.write_text(original)
        native_model.keyword_gather(self.root)
        proof = self.lib.read_text()
        for path in ("-in_err-found", "-else-found", "-in_err-sequence", ""):
            key = f"keyword_gather-returns{path}-clause-model known = keyword_gather_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.keyword_item-found.ensures.argument k tag f", body)
            for fact in ("new", "new-2", "add_keyword_item-sequence", "repeat_keywords-sequence"):
                self.assertEqual(f"known.{fact}.ensures" in body, path in ("-in_err-sequence", ""))
            self.assertEqual("known.matched.ensures.value" in body, not path)
        for path in ("-in_err-found", ""):
            key = f"keywords_only-returns{path}-clause-model known = keywords_only_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.keyword_gather-found.ensures.model k tag f", body)
            self.assertEqual("known.match-found.branch" in body, not path)
        self.assertEqual(port_runtime.erase("parser/argument", original).split(),
                         port_runtime.erase("parser/argument", source.read_text()).split())

    def test_keyword_loop_extends_only_the_selected_list_on_an_advancing_hit(self):
        source = self.root / "src/parser/argument.rt"
        original = (native_model.link.RATTLE / "src/parser/argument.rt").read_text()
        source.write_text(original)
        inv = self.lib.with_name("Invariants.antt")
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.keyword_loop(self.root)
        proof = self.lib.read_text()
        self.assertIn("now.args.which now.args.sequence now.state.old now.sequence", inv.read_text())
        self.assertIn("add_keyword_item-returns-clause-model known = add_keyword_model", proof)
        for suffix, op in (("loop-found-init", "begin_keywords"), ("loop-found-preserved", "keep_keyword"),
                           ("returns-in_err-found-clause-model", "end_keywords"), ("returns-clause-model", "end_keywords")):
            key = f"parser-argument-repeat_keywords-{suffix} known = "
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn(f"{op} known.args.source.now known.args.state.old known.args.budget known.args.which", body)
            self.assertEqual("known.comma_keyword_item-found.ensures.argument" in body, op != "begin_keywords")
            self.assertEqual("known.add_keyword_item-sequence.ensures.model" in body, op == "keep_keyword")
            self.assertEqual("known.item_pos.is" in body, op == "keep_keyword")
            self.assertEqual("known.after-match-found-2.branch" in body, suffix == "returns-clause-model")
        self.assertEqual(port_runtime.erase("parser/argument", original).split(),
                         port_runtime.erase("parser/argument", source.read_text()).split())

    def test_keyword_arguments_select_the_spread_rule_only_after_a_named_miss(self):
        source = self.root / "src/parser/argument.rt"
        original = (native_model.link.RATTLE / "src/parser/argument.rt").read_text()
        source.write_text(original)
        native_model.keyword_arguments(self.root)
        proof = self.lib.read_text()

        def clause(rule, path=""):
            key = f"parser-argument-{rule}-returns{path}-clause-argument known = "
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        for path in ("-then-not-at", "-in_err-found", "-else-found", ""):
            body = clause("named_keyword", path)
            self.assertEqual("known.parse_expression-found.ensures.expr" in body, path != "-then-not-at")
            self.assertEqual("known.element-value.is" in body, not path)
            self.assertEqual("known.finish.ensures.model" in body, not path)
        for form in ("starred", "double_starred"):
            rule = "parse_kwarg_or_" + form
            for path in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
                body = clause(rule, path)
                self.assertEqual("known.named_keyword-found.ensures.argument" in body, path != "-in_err-budget")
                self.assertEqual("known.parse_starred_expression.ensures.slice n" in body, not path and form == "starred")
                self.assertEqual("known.finish.ensures.model" in body, not path and form == "double_starred")
            self.assertIn(f"way.{rule}.ensures.argument", clause("keyword_item"))
        self.assertNotIn("known.keyword_item", clause("comma_keyword_item", "-then-not-at"))
        self.assertIn("known.keyword_item.ensures.argument k tag n", clause("comma_keyword_item"))
        self.assertEqual(port_runtime.erase("parser/argument", original).split(),
                         port_runtime.erase("parser/argument", source.read_text()).split())

    def test_argument_items_only_apply_the_suffix_check_on_the_fallback(self):
        source = self.root / "src/parser/argument.rt"
        original = (native_model.link.RATTLE / "src/parser/argument.rt").read_text()
        source.write_text(original)
        native_model.argument_items(self.root)
        proof = self.lib.read_text()
        for rule, head, fallback in (
            ("named_or_plain_expression", "parse_assignment_expression", "parse_expression"),
            ("argument_item", "parse_starred_expression", "named_or_plain_expression"),
        ):
            for path in ("-in_err-found", "-in-Some", "-in_err-found-2", "-else-found", "-then-at", ""):
                key = f"parser-argument-{rule}-returns{path}-clause-argument known = "
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.{head}-found.ensures", body)
                self.assertEqual(f"known.{fallback}-found.ensures" in body, path not in ("-in_err-found", "-in-Some"))
                self.assertEqual("known.in-Some-found.field-0" in body, path in ("-then-at", ""))
                self.assertEqual("λ n." in body, rule == "argument_item")
        self.assertEqual(port_runtime.erase("parser/argument", original).split(),
                         port_runtime.erase("parser/argument", source.read_text()).split())

    def test_assignment_builds_the_target_only_after_the_right_hand_side(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        gate = "src/parser/argument.rt"
        (self.root / gate).write_text((native_model.link.RATTLE / gate).read_text())
        native_model.named_expressions(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count(" = assignment_model "), 6)
        self.assertEqual(proof.count("known.store_name-target.ensures.model"), 2)
        self.assertEqual(proof.count("known.parse_expression-found.ensures.expr"), 4)
        self.assertEqual(proof.count("known.expression_without_walrus.ensures.edge"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)
        self.assertIn("known.starred-found.ensures.built", proof)
        self.assertIn("known.parse_named_expression.ensures.named", proof)

    def test_literal_strings_reuses_the_atom_start_test_and_both_lookup_paths(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_atoms.literal_strings(self.root, native_model.paths, native_model.MEMO_ARGS[:-1])
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        miss = proof.split("literal_strings-returns-then-not-at-clause-gate known =", 1)[1].split("\n\n", 1)[0]
        self.assertNotIn("known.parse_strings", miss)
        self.assertEqual(proof.count("known.parse_strings.ensures.strings (ready "), 3)

    def test_target_attribute_requires_opposite_lookahead_in_load_and_final_contexts(self):
        path = "src/parser/target.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.target_attributes(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/target", original).split(),
                         port_runtime.erase("parser/target", linked).split())
        self.assertIn("targetattribute.Target source.now state.old state.new pos budget ctx result", linked)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_t_primary-found.ensures.whole ready"), 6)
        self.assertEqual(proof.count("known.parse_t_primary-found.ensures.growing n ready"), 6)
        for rule, accepted in (("t_primary_attribute", "true"), ("attribute_target", "false")):
            term = proof.split(f"{rule}-returns-clause-target_attr known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn(f"known.borrow-followed_by_lookahead.new, Ok {accepted}", term)
            self.assertIn("known.element-value.value", term)
            self.assertIn("known.finish.ensures.model", term)

    def test_target_subscripts_look_ahead_only_after_the_closing_bracket(self):
        path = "src/parser/target.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.target_subscripts(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/target", original).split(),
                         port_runtime.erase("parser/target", linked).split())
        self.assertIn("targetsubscript.Target source.now state.old state.new pos budget ctx result", linked)
        proof = self.lib.read_text()
        for rule, accepted in (("t_primary_subscript", "true"), ("subscript_target", "false")):
            def term(suffix):
                return proof.split(f"{rule}-returns{suffix}-clause-target_sub known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_slices-found.ensures.tuple", term("-then-not-at-2"))
            self.assertNotIn("followed_by_lookahead", term("-then-not-at-2"))
            self.assertIn(f"known.borrow-followed_by_lookahead.new, Ok {accepted}", term(""))
            self.assertIn("known.finish.ensures.model", term(""))

    def test_final_targets_keep_the_context_across_attribute_and_subscript_misses(self):
        path = "src/parser/target.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.target_final(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/target", original).split(),
                         port_runtime.erase("parser/target", linked).split())
        proof = self.lib.read_text()
        for rule, context, last in (
            ("target_with_star_atom_raw", "targetStore", "parse_star_atom"),
            ("del_target_raw", "targetDel", "parse_del_t_atom"),
            ("parse_single_subscript_attribute_target", "targetStore", None),
        ):
            term = proof.split(f"{rule}-returns-clause-final_target known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn(f"known.attribute_target-found.ensures.target_attr {context} refl n", term)
            suffix = "-found" if last else ""
            self.assertIn(f"known.subscript_target{suffix}.ensures.target_sub {context} refl n", term)
            if last:
                self.assertIn(f"known.{last}.ensures.target_atom n", term)
            else:
                self.assertNotIn("ensures.target_atom", term)
                self.assertIn("known.in_ok-budget.field-0", term)

    def test_assignment_runs_the_scan_before_descending_and_retries_only_on_miss(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.assignment(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        proof = self.lib.read_text()

        def clause(name, suffix=""):
            return proof.split(f"{name}-returns{suffix}-clause-assignment known =", 1)[1].split("\n\n", 1)[0]

        skip = clause("parse_assignment", "-then-no_assignment_marker")
        self.assertIn("known.no_assignment_marker.ensures.model", skip)
        self.assertNotIn("assignment_full", skip)
        self.assertIn("known.assignment_full.ensures.assignment", clause("parse_assignment"))
        self.assertNotIn("annotated_name", clause("assignment_full", "-in_err-budget"))
        names = ("annotated_name", "annotated_target", "chained_assignment", "augmented_assignment")
        for index, suffix in enumerate(("", "-2", "-3")):
            for outcome in ("-in_err-found", "-in-Some"):
                term = clause("assignment_full", outcome + suffix)
                self.assertIn(f"known.{names[index]}-found.ensures.assignment f", term)
                self.assertNotIn(names[index + 1], term)
        self.assertIn("known.augmented_assignment.ensures.assignment f", clause("assignment_full"))

    def test_chained_assignment_checks_the_value_boundary_before_storing_the_targets(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.chained_assignment(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        proof = self.lib.read_text()

        def clause(suffix):
            return proof.split(f"chained_assignment-returns{suffix}-clause-assignment known =", 1)[1].split("\n\n", 1)[0]

        for suffix in ("-in_err-targets", "-then-end-pos"):
            self.assertIn("known.repeat_assigned_target-targets.ensures.assigned", clause(suffix))
            self.assertNotIn("parse_annotated_rhs", clause(suffix))
        for suffix in ("-in_err-found", "-else-found", "-then-at"):
            self.assertNotIn("add_list", clause(suffix))
        self.assertNotIn("known.finish", clause("-in_err-targets-2"))
        saved = clause("")
        self.assertIn("known.parse_annotated_rhs-found.ensures.emission f ready", saved)
        self.assertIn("known.in_ok-targets.field-0.items", saved)
        self.assertIn("known.add_list-targets.ensures.model", saved)
        self.assertIn("known.finish.ensures.model", saved)

    def test_assignment_loop_adds_a_target_only_after_equals(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.assigned_targets(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        self.assertIn("TrackAssigned now.args.source.now now.args.state.old now.args.budget", inv.read_text())
        proof = self.lib.read_text()

        def clause(path):
            return proof.split(f"repeat_assigned_target-{path} known =", 1)[1].split("\n\n", 1)[0]

        skip = clause("returns-then-no_assignment_marker-clause-assigned")
        self.assertIn("skip_targets", skip)
        self.assertNotIn("parse_star_targets", skip)
        for exit_name in ("in_err-found", "else-found", "then-not-at"):
            term = clause(f"returns-{exit_name}-clause-assigned")
            self.assertIn("known.parse_star_targets-found.ensures.targets", term)
            self.assertNotIn("known.borrow-push", term)
        step = clause("loop-state-preserved")
        self.assertIn("known.no_assignment_marker.ensures.model", step)
        self.assertIn("known.borrow-push.new", step)
        self.assertIn("known.in-Some.field-0.end + 1", step)
        self.assertIn("known.wide_words.address_space", step)

    def test_assignment_lookahead_checks_both_limits_and_each_token_exit(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        tokens = (native_model.link.RATTLE / "src/token.rt").read_text()
        native_model.assignment_scan(self.root, set(re.findall(r"^    (\w+),$", tokens, re.M)))
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        self.assertIn(" × TrackMarkers now.args.state.now now.args.pos now.args.chain now.i;", inv.read_text())
        proof = self.lib.read_text()
        self.assertIn("hit.matches!in-Equal.is", proof)
        self.assertIn("known.assignment_marker.ensures.model", proof)
        self.assertIn("loop-i-preserved known = (grind default_tactic, skip_marker", proof)
        for exit_name, lemma in (("-then-budget-le600", "low"), ("-then-sub-gt32", "end_scan"),
                                 ("-then-eq", "end_scan"), ("-then-assignment_marker", "end_scan"), ("", "end_scan")):
            self.assertIn(f"no_assignment_marker-returns{exit_name}-clause-model known = {lemma}", proof)

    def test_augmented_assignment_commits_only_after_target_operator_and_value(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.augmented_assignment(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        proof = self.lib.read_text()

        def clause(suffix):
            return proof.split(f"augmented_assignment-returns{suffix}-clause-assignment known =", 1)[1].split("\n\n", 1)[0]

        children = ("parse_single_target", "parse_augassign", "parse_annotated_rhs", "finish")
        for index, suffix in enumerate(("", "-2", "-3")):
            for path in ("-in_err-found", "-else-found"):
                term = clause(path + suffix)
                self.assertIn(f"known.{children[index]}-found.result", term)
                self.assertNotIn(f"known.{children[index + 1]}", term)
        saved = clause("")
        self.assertIn("known.parse_single_target-found.ensures.single f ready", saved)
        self.assertIn("known.parse_augassign-found.ensures.model", saved)
        self.assertIn("known.parse_annotated_rhs-found.ensures.emission f", saved)
        self.assertIn("known.finish.ensures.model", saved)

    def test_annotated_target_retries_members_on_a_group_miss_and_requires_colon(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.annotated_target(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        proof = self.lib.read_text()

        def clause(suffix):
            return proof.split(f"annotated_target-returns{suffix}-clause-assignment known =", 1)[1].split("\n\n", 1)[0]

        self.assertNotIn("parse_single_subscript_attribute_target", clause("-in_err-found"))
        self.assertIn("ensures.final_target f", clause("-in_err-found-2"))
        self.assertNotIn("parse_expression", clause("-then-not-at"))
        self.assertNotIn("annotation_value", clause("-else-found-2"))
        self.assertNotIn("known.finish", clause("-in_err-value"))
        saved = clause("")
        self.assertIn("known.parenthesized_single_target-found.ensures.annotation f", saved)
        self.assertIn("way.parse_single_subscript_attribute_target-found.ensures.final_target f", saved)
        self.assertIn("known.annotation_value-value.ensures.annotation f", saved)
        self.assertIn("known.finish.ensures.model", saved)

    def test_starred_parameters_read_the_matching_default_before_finishing(self):
        path = "src/parser/type_param.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.starred_parameters(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/type_param", original).split(),
                         port_runtime.erase("parser/type_param", linked).split())
        proof = self.lib.read_text()
        for name, child in (("type_var_tuple", "parse_type_param_starred_default"),
                            ("param_spec", "parse_type_param_default")):
            def clause(suffix):
                key = f"{name}-returns{suffix}-clause-parameter known ="
                return proof.split(key, 1)[1].split("\n\n", 1)[0]

            self.assertNotIn(child, clause("-then-not-at"))
            self.assertIn(f"known.{child}-found.ensures.edge (ready starts)", clause("-in_err-found"))
            self.assertNotIn("known.finish", clause("-in_err-found"))
            self.assertIn("known.match-found.branch", clause(""))
            self.assertIn("known.node_range.ensures.model", clause(""))
            self.assertIn("known.finish.ensures.model", clause(""))

    def test_type_variable_reads_the_default_after_the_bound_and_retries_only_on_miss(self):
        path = "src/parser/type_param.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.type_parameter(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/type_param", original).split(),
                         port_runtime.erase("parser/type_param", linked).split())
        proof = self.lib.read_text()

        def clause(name, suffix=""):
            key = f"{name}-returns{suffix}-clause-parameter known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        self.assertNotIn("parse_type_param_bound", clause("type_var", "-then-not-at"))
        self.assertNotIn("parse_type_param_default", clause("type_var", "-in_err-found"))
        self.assertNotIn("known.finish", clause("type_var", "-in_err-found-2"))
        self.assertIn("known.match-found-2.branch", clause("type_var"))
        self.assertIn("way.in-None-found.is", clause("type_var"))
        self.assertIn("known.parse_type_param_default-found.ensures.edge (allowed)", clause("type_var"))
        self.assertNotIn("type_var", clause("parse_type_param", "-in_err-budget"))
        self.assertNotIn("type_var_tuple", clause("parse_type_param", "-in-Some"))
        self.assertNotIn("param_spec", clause("parse_type_param", "-in_err-found-2"))
        self.assertIn("known.param_spec.ensures.parameter", clause("parse_type_param"))

    def test_type_parameters_follow_the_separated_loop_and_require_the_closing_bracket(self):
        path = "src/parser/type_param.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.type_parameters(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/type_param", original).split(),
                         port_runtime.erase("parser/type_param", linked).split())
        proof = self.lib.read_text()

        def clause(name, suffix=""):
            key = f"{name}-returns{suffix}-clause-parameters known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        item = "parse_type_param_seq"
        self.assertNotIn("repeat_separated", clause(item, "-else-found"))
        self.assertIn("known.parse_type_param-found.ensures.parameter", clause(item))
        for suffix in ("-in_err-sequence", ""):
            self.assertIn("ensures.items type_tag refl parameter_items 0", clause(item, suffix))
        self.assertNotIn("optional-end", clause(item, "-in_err-sequence"))
        self.assertIn("known.optional-end.ensures.model", clause(item))
        self.assertNotIn(item, clause("parse_type_params", "-then-not-at"))
        self.assertIn("known.parse_type_param_seq-found.ensures.parameters", clause("parse_type_params", "-then-not-at-2"))

    def test_type_alias_only_allocates_after_parameters_equals_and_value(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.type_alias(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        proof = self.lib.read_text()

        def clause(suffix):
            return proof.split(f"parse_type_alias-returns{suffix}-clause-alias known =", 1)[1].split("\n\n", 1)[0]

        self.assertNotIn("parse_type_params", clause("-then-not-at"))
        self.assertNotIn("parse_expression", clause("-then-not-at-2"))
        self.assertNotIn("store_name", clause("-else-found"))
        self.assertNotIn("add_list", clause("-in_err-name"))
        self.assertNotIn("known.finish", clause("-in_err-type_params"))
        self.assertIn("known.parse_type_params-found.ensures.parameters", clause(""))
        self.assertIn("known.add_list-type_params.ensures.model", clause(""))
        self.assertIn("known.finish.ensures.model", clause(""))

    def test_annotated_name_stores_the_name_after_the_annotation_and_optional_value(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.annotated_name(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        proof = self.lib.read_text()

        def clause(suffix):
            return proof.split(f"annotated_name-returns{suffix}-clause-assignment known =", 1)[1].split("\n\n", 1)[0]

        self.assertNotIn("parse_expression", clause("-then-not-at"))
        self.assertNotIn("annotation_value", clause("-else-found"))
        self.assertNotIn("store_name", clause("-in_err-value"))
        self.assertNotIn("known.finish", clause("-in_err-target"))
        saved = clause("")
        self.assertIn("known.parse_expression-found.ensures.expr f (ready starts).0", saved)
        self.assertIn("known.annotation_value-value.ensures.annotation f", saved)
        self.assertIn("known.annotation_value-value.ensures.frame.0", saved)
        self.assertIn("known.store_name-target.ensures.model", saved)
        self.assertIn("known.finish.ensures.model", saved)

    def test_annotation_reads_a_value_only_after_equals_and_reuses_the_single_target_group(self):
        path = "src/parser/statement.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.annotation_parts(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        proof = self.lib.read_text()

        def clause(name, suffix):
            return proof.split(f"{name}-returns{suffix}-clause-annotation known =", 1)[1].split("\n\n", 1)[0]

        for name, child in (("parenthesized_single_target", "parse_single_target"),
                            ("annotation_value", "parse_annotated_rhs")):
            self.assertNotIn(child, clause(name, "-then-not-at"))
            for suffix in ("-in_err-found", ""):
                self.assertIn(f"known.{child}-found.result", clause(name, suffix))
        self.assertIn("known.parse_single_target-found.ensures.single f ready",
                      clause("parenthesized_single_target", "-then-not-at-2"))
        self.assertEqual(proof.count("known.parse_annotated_rhs-found.ensures.emission"), 2)

    def test_single_target_retries_name_and_group_only_after_a_member_miss(self):
        path = "src/parser/target.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.single_targets(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/target", original).split(),
                         port_runtime.erase("parser/target", linked).split())
        proof = self.lib.read_text()

        def clause(name, suffix=""):
            return proof.split(f"{name}-returns{suffix}-clause-single known =", 1)[1].split("\n\n", 1)[0]

        entry = "parse_single_target"
        group = "single_target_group"
        self.assertNotIn("parse_single_subscript", clause(entry, "-in_err-budget"))
        self.assertNotIn("store_name", clause(entry, "-in-Some"))
        self.assertIn("known.store_name-name.ensures.model", clause(entry, "-then-at"))
        self.assertIn("known.parse_single_subscript_attribute_target-found.ensures.final_target f", clause(entry))
        self.assertIn("known.single_target_group.ensures.single f", clause(entry))
        self.assertNotIn("parse_single_target", clause(group, "-then-not-at"))
        for suffix in ("-then-not-at-2", ""):
            self.assertIn("known.parse_single_target-found.ensures.single f ready", clause(group, suffix))

    def test_starred_target_descends_only_past_one_star_and_shares_target_dispatch(self):
        names = ("parser", "parser/target")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.starred_targets(self.root)
        native_model.target_memo(self.root)
        for name in names:
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        miss = proof.split("starred_target-returns-then-at-clause-marked known =", 1)[1].split("\n\n", 1)[0]
        self.assertIn("way.at-else-not-at.ensures.value", miss)
        self.assertNotIn("parse_star_target", miss)
        self.assertEqual(proof.count("known.parse_star_target-found.ensures.targets n (ready"), 3)
        self.assertIn("known.starred_target-found.ensures.marked f", proof)
        self.assertIn("known.parse_target_with_star_atom.ensures.targets f", proof)
        for slot, name in enumerate(("target_with_star_atom", "del_target", "star_target")):
            self.assertIn(f"way.{name}_raw.ensures.final_target", proof)
            term = proof.split(f"parse_{name}-returns-clause-targets known =", 1)[1].split("\n\n", 1)[0]
            cached = f"(known.memoized.ensures.targets f).{slot}"
            self.assertIn(cached + ("" if name == "star_target" else " refl"), term)
        self.assertIn("way.memo_dispatch-found.ensures.targets", proof)
        self.assertIn("way.remember.ensures", proof)

    def test_target_entry_preserves_the_slice_index_through_a_fresh_lookup(self):
        names = ("parser", "parser/target")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.target_entry(self.root)
        for name in names:
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertIn("way.grow.ensures.target", proof)
        self.assertIn("(known.left_recursive.ensures.model, known.left_recursive.ensures.target)", proof)
        self.assertIn("parse_t_primary-returns-in_err-budget-clause-growing", proof)

    def test_target_dispatch_uses_each_suffix_before_the_atom(self):
        names = ("parser", "parser/target")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.target_calls(self.root)
        for name in names:
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertIn("way.t_primary_raw.ensures.target_member n", proof)
        self.assertEqual(proof.count("known.parse_t_primary-found.ensures.whole ready"), 19)
        self.assertEqual(proof.count("known.parse_genexp-found.ensures.comprehension"), 7)
        self.assertEqual(proof.count("known.parse_arguments-found.ensures.model"), 7)
        self.assertEqual(proof.count("known.match-found-2.value-field-2"), 6)
        self.assertEqual(proof.count("known.followed_by_lookahead.ensures.model"), 10)
        self.assertEqual(proof.count("known.singleton_seq.ensures.model"), 3)
        self.assertEqual(proof.count("known.add_list-keywords.ensures.model"), 4)
        for child, label, count in (("attribute", "target_attr", 9), ("subscript", "target_sub n", 7),
                                    ("generator", "target_call n", 5), ("call", "target_call n", 3)):
            self.assertEqual(proof.count(f"known.t_primary_{child}-found.ensures.{label}"), count)
        self.assertEqual(proof.count("known.t_primary_atom.ensures.target_base"), 1)

    def test_target_primary_keeps_an_atom_only_on_positive_lookahead(self):
        names = ("parser", "parser/target")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.target_lookahead(self.root)
        for name in names:
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_atom-found.ensures.display ready"), 5)
        self.assertEqual(proof.count("known.followed_by_lookahead.ensures.model"), 3)
        self.assertIn("known.args.state.new, Ok false", proof)
        self.assertIn("known.args.state.new, Ok true", proof)
        self.assertIn("known.args.state.new, Err known.in_err-followed_by_lookahead.field-0", proof)
        self.assertIn("way.t_primary_atom.ensures.target_base", proof)

    def test_atom_links_six_token_cases_and_the_first_primary_round(self):
        for file in ("src/parser/expression.rt", "src/parser.rt"):
            (self.root / file).write_text((native_model.link.RATTLE / file).read_text())
        native_model.atoms(self.root)
        for name in ("parser/expression", "parser"):
            original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
            linked = (self.root / f"src/{name}.rt").read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count(" = display_atom "), 17)
        for case in ("add_name-node", "add_constant", "add_number", "add_constant-then-at-3"):
            self.assertIn(f"known.{case}.ensures.model", proof)
        self.assertIn("known.in-Some-found-3.field-0", proof)
        self.assertIn("known.atom_strings-found.ensures.gate ready.0", proof)
        self.assertIn("way.parse_atom.ensures.display", proof)

    def test_display_choices_reach_atom_and_primary_and_retry_patterns_on_a_miss(self):
        names = ("parser", "parser/expression", "parser/pattern")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.native_displays.choices(self.root, native_model.paths, native_model.pattern_signature,
                                             native_model.choice_evidence)
        native_model.atoms(self.root)
        for name in names:
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count(" = display_atom "), 17)
        self.assertIn("way.parse_atom.ensures.display", proof)
        self.assertIn("known.atom_strings-found.ensures.gate ready.0", proof)
        self.assertIn("known.atom_parenthesized-found.ensures.display (ready.1", proof)
        self.assertIn("known.atom_bracketed-found.ensures.display (ready.2", proof)
        self.assertIn("known.atom_braced-found.ensures.display (ready.3", proof)
        self.assertEqual(proof.count("known.parse_dict-found.ensures.display ready.0 ready.1"), 7)
        self.assertEqual(proof.count("known.parse_set-found.ensures.display"), 5)
        self.assertEqual(proof.count("known.parse_dictcomp-found.ensures.comprehension ready.0 ready.1"), 3)
        for name in ("parse_genexp", "parse_listcomp", "parse_setcomp"):
            self.assertEqual(proof.count(f"known.{name}.ensures.comprehension ready.0 ready.1"), 1)
            self.assertNotIn(f"known.{name}.ensures.opening", proof)
        self.assertEqual(proof.count("known.parse_group-found.ensures.edge"), 3)
        self.assertEqual(proof.count("known.bracket_sequence-found.ensures.display level"), 3)
        self.assertEqual(proof.count("known.parenthesized_sequence.ensures.display level"), 1)

    def test_dotted_names_link_the_growth_cycle_without_changing_the_loop(self):
        files = ("src/parser.rt", "src/parser/import.rt", "proofs/Invariants.antt")
        for file in files:
            (self.root / file).write_text((native_model.link.RATTLE / file).read_text())
        native_model.cached_calls(self.root)
        native_model.dotted_names(self.root)
        for name in ("parser", "parser/import"):
            original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
            linked = (self.root / f"src/{name}.rt").read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        parser = (self.root / files[0]).read_text()
        self.assertIn("#[inline(always)]\nfn memo_dispatch(", parser)
        self.assertIn("#[inline]\nfn left_recursive(", parser)
        for model in ("dotted.Left", "growth.Grow", "growth.Round", "growth.Dispatch"):
            self.assertIn(f"ensures model {{ {model} source.now state.old state.new pos budget rule result }}", parser)
        invariant = (self.root / files[2]).read_text().split("parser-grow = record {", 1)[1].split("\n}", 1)[0]
        self.assertIn("Preserves now.args.state.old now.state.old ×", invariant)
        self.assertIn("TrackGrowth Supported now.args.source.now", invariant)
        self.assertIn("ActivePrimary now.args.source.now", invariant)
        self.assertIn("ensures primary { indexgrowth.Primary ", parser)
        self.assertIn("ActiveTarget now.args.source.now", invariant)
        self.assertIn("ensures target { targetgrowth.Primary ", parser)
        self.assertIn("now.state.old now.best now.best_end", invariant)
        self.assertIn("loop-state-measure = λ now. 18446744073709551616 - now.best_end", invariant)
        proof = self.lib.read_text()
        for suffix in ("-then-stop_growth", "-in_err-found", ""):
            clause = f"parser-grow-returns{suffix}-clause-model known = "
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("StaticRules known.args.source.now", body)
            self.assertIn("known.memo_put.ensures.model", body)
            self.assertIn("known.stop_growth.ensures.model", body)
            for fn in ("first_round", "memo_dispatch"):
                self.assertEqual(f"way.{fn}-found.ensures.model" in body, suffix != "-then-stop_growth")
            primary = proof.split(f"parser-grow-returns{suffix}-clause-primary known = ", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.loop-state.invariant.2 n", primary)
            self.assertIn("known.stop_growth.ensures.model", primary)
            self.assertEqual("way.first_round-found.ensures.display" in primary, suffix != "-then-stop_growth")
            target = proof.split(f"parser-grow-returns{suffix}-clause-target known = ", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.loop-state.invariant.3 n", target)
            self.assertIn("known.stop_growth.ensures.model", target)
            for call in ("first_round-found.ensures.target_base", "memo_dispatch-found.ensures.target_member n"):
                self.assertEqual(f"way.{call}" in target, suffix != "-then-stop_growth")
        self.assertIn("keep_loop targetKey atomAllowed (TargetLater n)", proof)
        self.assertIn("from Rattle.seedbed_python.specs.DisplayChoice use Allowed as atomAllowed", proof)
        self.assertIn("keep_loop primaryKey atomAllowed (Later n)", proof)
        self.assertIn("way.memo_dispatch-found.ensures.member n", proof)
        self.assertNotIn("nextIndex", proof)
        for fn in ("parse_dotted_name-found", "dotted_name_extend-found", "dotted_name_raw", "attr_raw", "memo_dispatch",
                   "left_recursive", "grow", "memo_get"):
            self.assertIn(f".{fn}.ensures.model", proof)

    def test_attributes_use_cached_recursion_and_only_read_a_name_after_a_dot(self):
        source = self.root / "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / "src/parser/pattern.rt").read_text()
        source.write_text(original)
        native_model.attributes(self.root)
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", source.read_text()).split())
        proof = self.lib.read_text()
        self.assertIn("known.left_recursive.ensures.model", proof)
        for suffix in ("-in_err-found", "-else-found", "-then-not-at", ""):
            clause = f"attr_raw-returns{suffix}-clause-model known = attr_raw_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_name_or_attr-found.ensures.model", body)
            self.assertEqual("known.element-value.is" in body, not suffix)
            self.assertEqual("known.finish.ensures.model" in body, not suffix)
        for suffix in ("-in_err-found", "-in-Some", "-then-not-at", "-in_err-name", ""):
            clause = f"parse_name_or_attr-returns{suffix}-clause-model known = base_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.borrow-parse_attr.new", body)
            self.assertEqual("known.add_name-name.ensures.model" in body, suffix in ("-in_err-name", ""))

    def test_value_pattern_stops_before_a_dot_parenthesis_or_equals(self):
        source = self.root / "src/parser/pattern.rt"
        source.write_text((native_model.link.RATTLE / "src/parser/pattern.rt").read_text())
        native_model.attributes(self.root)
        proof = self.lib.read_text()
        for suffix in ("-in_err-budget", "-in_err-found", "-else-found", "-then-followed_by_pattern_stop", ""):
            clause = f"parse_value_pattern-returns{suffix}-clause-model known = value_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_attr-found.ensures.model" in body, suffix != "-in_err-budget")
            self.assertEqual("known.finish.ensures.model" in body, not suffix)

    def test_every_rule_result_conversion_links_errors_and_successful_returns(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        native_model.rule_values(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", linked).split())
        dispatch = (native_model.link.RATTLE / "src/parser/dispatch.rt").read_text()
        calls = re.findall(r"\bfrom_([a-z_]+)\(", dispatch)
        self.assertEqual(len(calls), 199)
        self.assertEqual(len(set(calls)), 11)
        proof = self.lib.read_text()
        for name in set(calls):
            body = linked.split(f"fn from_{name}(", 1)[1].split("\n}", 1)[0]
            model = name.title().replace("_", "")
            self.assertEqual(body.count("ensures projection {"), 1)
            if name not in {"node", "lookahead", "operator"}:
                tag = model[0].lower() + model[1:]
                self.assertIn(f"ensures projection {{ result ≡ rule_tag.encode rule_tag.{tag} step }}", body)
            self.assertIn(f"ensures model {{ rulevalues.{model} step result }}", body)
            for suffix in ("-in_err-step", ""):
                goal = f"parser-from_{name}-returns{suffix}-clause-model"
                self.assertIn(f"{goal} known = from_{name}_model known.args.step _", proof)

    def test_dispatch_uses_the_child_state_and_the_conversion_for_each_covered_arm(self):
        source = self.root / "src/parser/dispatch.rt"
        parser = self.root / "src/parser.rt"
        entry = (native_model.link.RATTLE / "src/parser.rt").read_text()
        parser.write_text(entry)
        original = (native_model.link.RATTLE / "src/parser/dispatch.rt").read_text()
        source.write_text(original)
        specs = self.root / "specs"
        specs.mkdir()
        native_rules.attach(self.root, native_model.paths)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser/dispatch", original).split(),
                         port_runtime.erase("parser/dispatch", linked).split())
        proof = self.lib.read_text()
        models = (specs / "RuleCalls.antt").read_text()
        self.assertEqual(port_runtime.erase("parser", entry).split(), port_runtime.erase("parser", parser.read_text()).split())
        owners = re.findall(r"impl (\w+Rule\d?) \{", original)
        exact = sum(map(len, native_rules.RULES.values()))
        layered = [leaf for names in native_rules.READY.values() for leaf in names.split()]
        self.assertEqual(len(layered), len(set(layered)))
        count = exact + len(layered)
        self.assertEqual(count, 199)
        self.assertIn("resolve (model.Rule-String-con model.StringRule-String-con) = refl", models)
        self.assertIn("StringRule.String = Call (late.StringRule-parse model.StringRule-String-con)", models)
        self.assertIn("way.parse_string.ensures.model way.from_node-in-String.ensures.model", proof)
        self.assertEqual(len(re.findall(r"^resolve \(.*\) = refl$", models, re.M)), count)
        self.assertEqual(proof.count("way.parse-in-"), len(owners) - 1)
        for suffix in ("-in_err-state", "-in_err-found", ""):
            clause = f"parser-parse_rule-returns{suffix}-clause-model known = public_rule"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.start_parser-state.ensures.model", body)
            self.assertEqual("known.parse-found.ensures.model" in body, suffix != "-in_err-state")
            self.assertEqual("way.end_offset-end.ensures.model" in body, not suffix)
        self.assertEqual(models.count(" = Call ("), count)
        self.assertEqual(proof.count("rule_call "), count)
        for owner in owners:
            block = linked.split(f"impl {owner} {{", 1)[1].split("\n}", 1)[0]
            self.assertIn(f"ensures model {{ rulecalls.{owner} self source.now state.old state.new pos budget", block)
            body = proof.split(f"known = select_{owner} ", 1)[1].split("\n\n", 1)[0]
            self.assertEqual(body.count("way.value-is"), block.count("Self::"))
            for name in native_rules.RULES.get(owner, ()):
                self.assertIn(f"way.{name.replace('-', '_')}.ensures.model", body)
        lemmas = (native_model.link.RATTLE / "linked/RuleReady.antt").read_text()
        self.assertEqual(sorted(re.findall(r"^  pub (\w+)_at :", lemmas, re.M)), sorted(layered))
        for (label, _), names in native_rules.READY.items():
            for leaf in names.split():
                self.assertIn(f"way.parse_{leaf}.ensures.{label}", proof)
                self.assertIn(f"rule_ready.{leaf}_at ", proof)
        self.assertNotIn("Free", models)
        self.assertIn("way.from_node-in-StarPattern.ensures.model", proof)
        self.assertIn("way.parse_attr.ensures.model way.from_node-in-Attr.ensures.model", proof)
        self.assertIn("way.parse_value_pattern.ensures.model way.from_node-in-ValuePattern.ensures.model", proof)
        self.assertIn("way.parse_name_or_attr.ensures.model way.from_node-in-NameOrAttr.ensures.model", proof)
        self.assertIn("way.from_node-in-LambdaParam.ensures.model", proof)
        self.assertIn("way.parse_import_from_as_names.ensures.model way.from_nodes-in-ImportFromAsNames.ensures.model", proof)
        self.assertIn("way.parse_dotted_name.ensures.model way.from_node-in-DottedName.ensures.model", proof)
        self.assertIn("way.parse_dotted_as_name.ensures.model way.from_node-in-DottedAsName.ensures.model", proof)
        self.assertIn("way.parse_dotted_as_names.ensures.model way.from_nodes-in-DottedAsNames.ensures.model", proof)
        self.assertIn("way.parse_import_name.ensures.model way.from_node.ensures.model", proof)
        self.assertIn("way.parse_import_from.ensures.model way.from_node-in-ImportFrom.ensures.model", proof)
        self.assertIn("way.parse_import_stmt.ensures.model way.from_node-in-ImportStmt.ensures.model", proof)
        self.assertIn("way.parse_import_from_targets.ensures.model way.from_nodes.ensures.model", proof)
        self.assertIn("way.from_operator.ensures.model", proof)
        self.assertIn("way.from_lookahead.ensures.model", proof)

    def test_dispatch_rejects_transposed_parser_calls(self):
        source = self.root / "src/parser/dispatch.rt"
        original = (native_model.link.RATTLE / "src/parser/dispatch.rt").read_text()
        source.write_text(re.sub("parse_(real|imaginary)_number", lambda m:
            "parse_real_number" if m[1] == "imaginary" else "parse_imaginary_number", original))
        with self.assertRaisesRegex(ValueError, "RealNumber calls parse_imaginary_number"):
            native_rules.attach(self.root, native_model.paths)

    def test_first_item_links_the_singleton_vector_and_preserves_its_end(self):
        originals = {}
        for module in ("parser/action", "parser/display", "parser"):
            path = f"src/{module}.rt"
            originals[module] = (native_model.link.RATTLE / path).read_text()
            (self.root / path).write_text(originals[module])
        native_model.singletons(self.root)
        for module, text in originals.items():
            linked = (self.root / f"src/{module}.rt").read_text()
            self.assertEqual(port_runtime.erase(module, text).split(), port_runtime.erase(module, linked).split())
        proof = self.lib.read_text()
        for fn, term in (("action-singleton_seq", "single_node known.args.node"),
                         ("action-singleton_range", "single_range known.args.range"),
                         ("display-singleton_optional", "single_key known.args.key")):
            self.assertIn(f"parser-{fn}-returns-clause-model known = {term} _", proof)
        self.assertIn("first_model known.args.value known.args.end _ known.singleton_seq.result "
                      "known.singleton_seq.ensures.model", proof)

    def test_prefix_loops_prove_absent_separator_child_failure_and_strict_progress(self):
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        files = {f"parser/{module}" for module, *_ in native_model.PREFIX_LOOPS}
        for name in files:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.comma_loops(self.root)
        for name in files:
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertIn("commas.Track commas.conditions", inv.read_text())
        for module, rule, child, label, spec in native_model.PREFIX_LOOPS:
            if module == "target":
                self.assertIn(f"targets.Track targets.{spec} ", inv.read_text())
                self.assertEqual(proof.count(f"λ f. commas.end_comma (targets.{spec} f) "), 3)
                self.assertEqual(proof.count(f"known.{child}-found.ensures.targets f"), 3)
            elif module == "expression":
                self.assertIn("commas.Track namedlists.named ", inv.read_text())
                self.assertEqual(proof.count("commas.end_comma namedlists.named "), 3)
                self.assertIn("commalists.Names ", (self.root / "src/parser/expression.rt").read_text())
            elif module == "pattern":
                instance = f"(commas.{spec}_at (patternentry.layer level))"
                self.assertIn(f"((level : ℕ) → commas.Track {instance}", inv.read_text())
                self.assertEqual(proof.count(f"λ level. commas.end_comma {instance} "), 3)
            else:
                self.assertIn(f"commas.Track commas.{spec} ", inv.read_text())
                self.assertEqual(proof.count(f"commas.end_comma commas.{spec} "), 3)
            self.assertEqual(proof.count(f"known.{child}-found.ensures.{label}"), 3)
            name = f"parser-{module}-repeat_{rule}"
            absent = proof.split(name + "-returns-then-not-at-clause-comma known =", 1)[1].split("\n\n", 1)[0]
            self.assertNotIn(f"known.{child}", absent)
            self.assertIn("known.if-end-end.is", proof.split(name + "-loop-state-preserved known =", 1)[1].split("\n\n", 1)[0])

    def test_comma_lists_keep_the_first_hit_and_only_four_consume_a_trailing_comma(self):
        files = {f"parser/{module}" for module, *_ in native_model.COMMA_LOOPS}
        for name in files:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.comma_lists(self.root)
        for name in files:
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        for module, rule, child, label, _ in native_model.COMMA_LOOPS:
            if module == "target":
                self.assertEqual(proof.count(f"known.{child}-found.ensures.targets f"), 4)
                self.assertEqual(proof.count(f"known.repeat_{rule}-sequence.ensures.comma f"), 2)
            elif module == "pattern":
                self.assertEqual(proof.count(f"known.repeat_{rule}-sequence.ensures.comma level"), 2)
            self.assertEqual(proof.count(f"known.{child}-found.ensures.{label}"), 4)
            self.assertEqual(proof.count(f"known.repeat_{rule}-sequence.ensures.comma"), 2)
        self.assertEqual(proof.count("known.optional-end.ensures.model"), 4)
        last = proof.split("parse_positional_patterns-returns-clause-gather known =", 1)[1]
        self.assertNotIn("known.optional-end", last)

    def test_star_targets_try_a_single_target_before_building_the_store_tuple(self):
        path = "src/parser/target.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.target_lists(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/target", original).split(),
                         port_runtime.erase("parser/target", linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_star_target-found.ensures.targets f"), 9)
        self.assertEqual(proof.count("known.repeat_star_target-sequence.ensures.comma f"), 3)
        comma = proof.split("single_star_target-returns-then-at-clause-targets known =", 1)[1].split("\n\n", 1)[0]
        self.assertIn("known.parse_star_target-found.ensures.targets f ready", comma)
        self.assertNotIn("known.add_list", comma)
        self.assertEqual(proof.count("known.optional-end.ensures.model"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)
        self.assertEqual(proof.count("known.single_star_target-found.ensures.targets f"), 3)
        self.assertEqual(proof.count("known.star_targets_tuple.ensures.targets f"), 1)
        self.assertIn("parse_star_targets-returns-in_err-budget-clause-targets", proof)

    def test_match_subject_falls_back_only_if_the_tuple_misses(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.match_subject(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        for suffix in ("-in_err-found", "-else-found", "-then-not-at", "-in_err-found-2", "-in_err-elts", ""):
            body = proof.split(f"subject_tuple-returns{suffix}-clause-action known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_star_named_expression-found.ensures.named", body)
            self.assertEqual("ensures.gather" in body, suffix in ("-in_err-found-2", "-in_err-elts", ""))
            self.assertEqual("known.add_list-elts.ensures.model" in body, suffix in ("-in_err-elts", ""))
            self.assertEqual("known.finish.ensures.model" in body, not suffix)
        for suffix in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
            body = proof.split(f"parse_subject_expr-returns{suffix}-clause-action known =", 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.subject_tuple-found.ensures.action" in body, suffix != "-in_err-budget")
            self.assertEqual("known.parse_named_expression.ensures.named" in body, not suffix)

    def test_sequence_front_requires_the_comma_and_prepends_only_to_a_matching_tail(self):
        for name in ("parser/expression", "parser/pattern"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.sequence_front(self.root)
        for name in ("parser/expression", "parser/pattern"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known = tuple_front "), 5)
        self.assertEqual(proof.count("known = λ level. pattern_front (patternentry.layer level) "), 6)
        self.assertIn("known.parse_maybe_sequence_pattern-found.ensures.gather level", proof)
        for rule in ("tuple_items", "parse_open_sequence_pattern"):
            miss = proof.split(rule + "-returns-then-not-at-clause-gather known =", 1)[1].split("\n\n", 1)[0]
            self.assertNotIn("ensures.gather", miss)
            match = proof.split(rule + "-returns-clause-gather known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("way.seq_insert_in_front.ensures.model", match)
            self.assertIn("way.singleton_seq.ensures.model", match)

    def test_tuple_targets_only_retry_the_singleton_on_no_progress_or_a_miss(self):
        path = "src/parser/target.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.target_sequences(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/target", original).split(),
                         port_runtime.erase("parser/target", linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_star_target-found.ensures.targets f"), 9)
        self.assertEqual(proof.count("known.repeat_star_target-sequence.ensures.comma f"), 3)
        self.assertIn("known.args.pos known.args.budget known.parse_star_target-found.result", proof)
        self.assertEqual(proof.count("known.optional-end.ensures.model"), 1)
        self.assertEqual(proof.count("known.singleton_seq.ensures.model"), 1)
        self.assertEqual(proof.count("known.star_targets_several-found.ensures.gather f"), 3)
        self.assertEqual(proof.count("known.star_targets_one_comma.ensures.gather f"), 1)
        self.assertIn("star_targets_several-returns-then-end-end-clause-gather", proof)

    def test_target_atoms_write_names_or_try_parentheses_tuples_and_lists_in_order(self):
        path = "src/parser/target.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.target_atoms(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/target", original).split(),
                         port_runtime.erase("parser/target", linked).split())
        proof = self.lib.read_text()
        for op, group, pair, items in (("store_name", "parenthesized_target", "tuple_target", "list_target"),
                                       ("add_name", "del_parenthesized", "del_tuple", "del_list")):
            self.assertEqual(proof.count(f"known.{op}-name.ensures.model"), 2)
            self.assertEqual(proof.count(f"known.{group}-found.ensures.edge f"), 5)
            child = "parse_del_target" if op == "add_name" else "parse_target_with_star_atom"
            head = f"{group}-returns"
            missing = proof.split(f"{head}-then-not-at-clause-edge known =", 1)[1].split("\n\n", 1)[0]
            self.assertNotIn(child, missing)
            for suffix in ("-in_err-found", "-then-not-at-2", ""):
                call = proof.split(f"{head}{suffix}-clause-edge known =", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.{child}-found.ensures.lookup ready", call)
                self.assertIn(f"known.{child}-found.ensures.targets f ready", call)
            self.assertEqual(proof.count(f"known.{pair}-found.ensures.display f"), 3)
            self.assertEqual(proof.count(f"known.{items}.ensures.display f"), 1)

    def test_displays_check_the_close_before_allocating_and_require_elements_in_sets(self):
        (self.root / "specs").mkdir()
        names = ("parser/expression", "parser/target", "parser/pattern")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.native_displays.attach(self.root, native_model.paths, native_model.pattern_signature)
        for name in names:
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        rules = (self.root / "specs/DisplayRules.antt").read_text()
        targets = (self.root / "specs/TargetDisplay.antt").read_text()
        self.assertEqual(rules.count(" = prove word_code"), 5)
        self.assertEqual(targets.count(" = via late."), 4)
        self.assertEqual(targets.count("_plan (starred n)"), 2)
        self.assertEqual(targets.count("_plan (inputs n).1"), 2)
        self.assertIn("late.parse-star_targets_tuple-seq (tuple_sequence (using target F)).1", rules)
        self.assertEqual(rules.count("false model.TokenKind-"), 1)
        self.assertIn("model.TokenKind-rbrace-con false model.TokenKind-lbrace-con", rules)
        proof = self.lib.read_text()
        for module, name, *_ in native_model.native_displays.RULES:
            prefix = f"parser-{module}-{name}-returns"
            miss = proof.split(prefix + "-then-not-at-2-clause-display known =", 1)[1].split("\n\n", 1)[0]
            self.assertNotIn("known.borrow-add_list", miss)
            match = proof.split(prefix + "-clause-display known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.finish.ensures.model", match)
            self.assertEqual("known.match-found" in match, name != "parse_set")
            if module == "target":
                self.assertIn(".ensures.gather f (ready", match)
                self.assertIn(".ensures.gather f (ready", miss)
            if module == "pattern":
                self.assertIn(".ensures.gather level (ready", match)
                self.assertIn(".ensures.gather level (ready", miss)

    def test_separated_item_preserves_the_next_position_and_checks_import_calls(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        native_model.separated_item(self.root)
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", source.read_text()).split())
        proof = self.lib.read_text()
        miss = proof.split("separated_item-returns-then-not-at-clause-model known =", 1)[1].split("\n\n", 1)[0]
        self.assertIn("known.separator.ensures.value", miss)
        self.assertNotIn("known.next", miss)
        hit = proof.split("separated_item-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
        indexed = proof.split("separated_item-returns-clause-items known =", 1)[1].split("\n\n", 1)[0]
        lines = proof.split("separated_item-returns-clause-lines known =", 1)[1]
        self.assertIn("way.in-SemiSimpleStmt.is, way.value-is, way.parse_simple_stmt.ensures.action", lines)
        self.assertIn("way.in-CommaWithItem.is, way.value-is, way.parse_with_item.ensures.action", lines)
        self.assertIn("way.in-VbarClosedPattern.is, way.value-is, (way.parse_closed_pattern.ensures.lookup, "
                      "way.parse_closed_pattern.ensures.patterns)", lines)
        self.assertEqual(lines.count("way.value-is"), 12)
        self.assertIn("way.slice_or_starred.ensures.slice", indexed)
        self.assertIn("way.parse_expression.ensures.expr", indexed)
        self.assertIn("way.parse_star_expression.ensures.star", indexed)
        self.assertIn("way.parse_type_param.ensures.parameter", indexed)
        self.assertIn("way.in-CommaArgument.is, way.value-is, way.argument_item.ensures.argument", indexed)
        self.assertEqual(indexed.count("way.value-is"), 12)
        self.assertIn("known.next.result, known.next.is", hit)
        self.assertIn("elim known.match-which.branch", hit)
        self.assertEqual(hit.count("way.value-is"), 12)
        for arm, proof in (("OrConjunction", "parse_conjunction.ensures.logic"),
                           ("AndInversion", "parse_inversion.ensures.prefix"),
                           ("VbarClosedPattern", "parse_closed_pattern.ensures.lookup")):
            self.assertIn(f"way.{proof}", hit)
            source.write_text(original.replace(f"Separated::{arm} =>", "Separated::Other =>"))
            with self.assertRaisesRegex(ValueError, "unexpected separated item"):
                native_model.separated_item(self.root)
        for arm, fn in (("CommaImportFromAsName", "parse_import_from_as_name"),
                        ("CommaDottedAsName", "parse_dotted_as_name")):
            self.assertIn(f"way.in-{arm}.is, way.value-is, way.{fn}.ensures.model", hit)
            source.write_text(original.replace(f"Separated::{arm} =>", "Separated::Other =>"))
            with self.assertRaisesRegex(ValueError, "unexpected separated item"):
                native_model.separated_item(self.root)

    def test_repeat_separated_tracks_the_sequence_and_parser_through_every_exit(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.repeat_separated(self.root)
        self.assertEqual(port_runtime.erase("parser", original).split(),
                         port_runtime.erase("parser", source.read_text()).split())
        loop = invariant.read_text().split("parser-repeat_separated = record {", 1)[1].split("\n}", 1)[0]
        self.assertIn("Preserves now.args.state.old now.state.old ×", loop)
        self.assertIn("TrackRepeat now.args.source.now now.args.state.old now.args.budget now.args.which", loop)
        self.assertIn("loop-found-measure = λ now. 18446744073709551616 - now.sequence.end", loop)
        proof = self.lib.read_text()
        self.assertIn("begin_repeat known.args.source.now", proof)
        self.assertIn("begin_items known.args.source.now", proof)
        self.assertIn("TrackIndexedItems now.args.source.now", loop)
        self.assertIn("TrackStatementItems now.args.source.now", loop)
        self.assertIn("begin_lines known.args.source.now", proof)
        self.assertEqual(proof.count("known.loop-found.invariant.3 known.separated_item-found.ensures.lines"), 3)
        self.assertEqual(proof.count("known.loop-found.invariant.2 known.separated_item-found.ensures.items"), 3)
        for path, key in (("loop-found-preserved", "known.borrow-push.new"),
                          ("returns-in_err-found-clause-model", "known.in_err-found.is"),
                          ("returns-clause-model", "known.after-match-found-2.branch")):
            body = proof.split(f"parser-repeat_separated-{path} known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.loop-found.invariant.1 known.separated_item-found.ensures.model", body)
            self.assertEqual("known.ranges-loop-found.sequence-items-facts.0" in body, path == "loop-found-preserved")
            self.assertIn(key, body)

    def test_lambda_repeat_tracks_the_plain_parameter_at_the_current_end(self):
        source = self.root / "src/parser/lambda.rt"
        original = (native_model.link.RATTLE / "src/parser/lambda.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.repeat_lambda_params(self.root)
        self.assertEqual(port_runtime.erase("parser/lambda", original).split(),
                         port_runtime.erase("parser/lambda", source.read_text()).split())
        self.assertIn("plainparams.Repeat source.now state.old budget sequence state.new result", source.read_text())
        name = "parser-lambda-repeat_param_no_default"
        loop = invariant.read_text().split(f"{name} = record {{", 1)[1].split("\n}", 1)[0]
        self.assertIn("TrackPlainParams now.args.source.now now.args.state.old now.args.budget now.args.sequence", loop)
        self.assertIn("loop-found-measure = λ now. 18446744073709551616 - now.sequence.end", loop)
        proof = self.lib.read_text()
        self.assertIn(f"{name}-loop-found-init known = (grind default_tactic, begin_params", proof)
        for path, key in (("loop-found-preserved", "known.borrow-push.new"),
                          ("returns-in_err-found-clause-model", "known.in_err-found.is"),
                          ("returns-clause-model", "known.after-match-found-2.branch")):
            body = proof.split(f"{name}-{path} known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.borrow-parse_lambda_param_no_default.new", body)
            self.assertIn("known.parse_lambda_param_no_default-found.ensures.model", body)
            self.assertIn(key, body)

    def test_lambda_slash_checks_progress_and_tries_comma_before_colon(self):
        source = self.root / "src/parser/lambda.rt"
        original = (native_model.link.RATTLE / "src/parser/lambda.rt").read_text()
        source.write_text(original)
        native_model.lambda_slash(self.root)
        self.assertEqual(port_runtime.erase("parser/lambda", original).split(),
                         port_runtime.erase("parser/lambda", source.read_text()).split())
        self.assertIn("parse-lambda-slash_no_default", native_rules.RULES["LambdaRule"])
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.repeat_param_no_default-plain.ensures.model"), 4)
        self.assertEqual(proof.count("known.follows.ensures.model"), 2)
        last = proof.split("parser-lambda-parse_lambda_slash_no_default-returns-clause-model known =", 1)[1]
        self.assertIn("slash_no_default_then-found.ensures.model model.seedbed_python-parser-lambda-Follow-comma-con", last)
        self.assertIn("slash_no_default_then.ensures.model model.Follow-colon-con", last)

    def test_number_boundaries_check_word_and_prefix_exits_separately(self):
        source = self.root / "src/lexer/number.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/number.rt").read_text()
        source.write_text(original)
        native_model.number_words(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        for name, contract, args, suffixes in (
            ("starts_with", "Starts", "pos word.now", ("-then-sub-len", "-then-source-word")),
            ("word_at", "At", "pos word.now", ("-then-not-starts_with",)),
            ("keyword_follows", "Follows", "pos", ()),
            ("end_of_number", "End", "end", ()),
        ):
            self.assertIn(f"ensures model {{ numberwords.{contract} source.now {args} result }}", linked)
            for suffix in (*suffixes, ""):
                self.assertIn(f"lexer-number-{name}-returns{suffix}-clause-model known =", proof)
        self.assertIn("numbers.Delimiter source.now end ⊎ numbers.Keyword source.now end", linked)
        self.assertEqual(port_runtime.erase("lexer/number", original).split(),
                         port_runtime.erase("lexer/number", linked).split())

    def test_number_tail_links_both_zero_exits_and_the_skipped_suffix(self):
        source = self.root / "src/lexer/number.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/number.rt").read_text()
        source.write_text(original)
        native_model.number_tail(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        for name, contract, args, suffixes in (
            ("skip_byte", "Skip", "pos lower upper", ()),
            ("only_zeros", "Only", "start end", ("-then-source-ne95",)),
            ("lex_imaginary", "Imaginary", "start", ()),
        ):
            self.assertIn(f"ensures model {{ numbertail.{contract} source.now {args} result }}", linked)
            for suffix in (*suffixes, ""):
                self.assertIn(f"{name}-returns{suffix}-clause-model known =", proof)
        self.assertIn("known.skip_byte.ensures.model", proof)
        self.assertIn("known.end_of_number.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/number", original).split(),
                         port_runtime.erase("lexer/number", linked).split())

    def test_fraction_and_exponent_keep_failed_groups_and_missing_digits_distinct(self):
        source = self.root / "src/lexer/number.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/number.rt").read_text()
        source.write_text(original)
        native_model.number_float(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        for name, contract, suffixes in (
            ("lex_fraction", "Fraction", ()),
            ("lex_exponent", "Exponent", ("-then-after-start", "-then-is_digit", "-then-digits-after")),
        ):
            self.assertIn(f"ensures model {{ numberfloat.{contract} source.now start result }}", linked)
            for suffix in (*suffixes, "-in_err-end", ""):
                self.assertIn(f"{name}-returns{suffix}-clause-model known = {name}_model", proof)
        self.assertIn("known.lex_imaginary-then-is_digit.ensures.model", proof)
        self.assertIn("known.end_of_number.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/number", original).split(),
                         port_runtime.erase("lexer/number", linked).split())

    def test_number_bases_link_first_and_last_digits_and_leading_zero_checks(self):
        source = self.root / "src/lexer/number.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/number.rt").read_text()
        source.write_text(original)
        native_model.number_base(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        for name, contract, suffixes in (
            ("lex_prefixed", "Prefixed", ("-then-not-in_radix", "-then-is_digit")),
            ("lex_decimal", "Decimal", ("-then-not-only_zeros", "-then-after-end")),
        ):
            self.assertIn(f"ensures model {{ numberbase.{contract} source.now start", linked)
            for suffix in (*suffixes, "-in_err-end", ""):
                self.assertIn(f"{name}-returns{suffix}-clause-model known = {name}_model", proof)
        for call in ("in_radix", "byte_at-2", "only_zeros", "lex_fraction", "lex_exponent"):
            self.assertIn(f"{call}.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/number", original).split(),
                         port_runtime.erase("lexer/number", linked).split())

    def test_number_start_uses_the_second_byte_only_after_zero(self):
        source = self.root / "src/lexer/number.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/number.rt").read_text()
        source.write_text(original)
        native_model.number_start(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        self.assertIn("ensures model { numberstart.Number source.now start result }", linked)
        self.assertIn("lex_number-returns-then-first-eq46-clause-model known = lex_number_model", proof)
        self.assertIn("lex_number-returns-clause-model known = lex_number_model", proof)
        self.assertIn("elim known.if-first-eq48.branch", proof)
        self.assertIn("elim known.match-radix.branch", proof)
        for call in ("lex_fraction", "prefix_radix-radix", "byte_at", "lex_prefixed", "lex_decimal"):
            self.assertIn(f"{call}.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/number", original).split(),
                         port_runtime.erase("lexer/number", linked).split())

    def test_grouped_digits_cover_each_radix_and_the_failed_separator(self):
        source = self.root / "src/lexer/number.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/number.rt").read_text()
        source.write_text(original)
        native_model.number_groups(self.root)
        linked = source.read_text()
        self.assertIn("ensures model { radixdigits.Scan source.now start radix result }", linked)
        self.assertIn("ensures model { numbergroups.Scan source.now start radix result }", linked)
        self.assertIn("ensures groups { numbers.Groups source.now radix start result }", linked)
        proof = self.lib.read_text()
        self.assertIn("scan_radix-returns-clause-model known = scan_radix_model", proof)
        for suffix in ("-then-not-in_radix", ""):
            self.assertIn(f"scan_groups-returns{suffix}-clause-model known = scan_groups_model", proof)
        self.assertEqual(port_runtime.erase("lexer/number", original).split(),
                         port_runtime.erase("lexer/number", linked).split())

    def test_binary_operator_checks_each_precedence_level_and_retains_the_bound(self):
        source = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        source.write_text(original)
        native_model.binary_operator(self.root)
        linked = source.read_text()
        self.assertIn("result ≡ Some op → pos < length state.now.tokens", linked)
        self.assertIn("ensures model { binaryoperator.Exact state.now pos level result }", linked)
        proof = self.lib.read_text().split("known = binary_operator", 1)[1]
        self.assertIn("known.match-level.branch", proof)
        for level in ("BitwiseOr", "BitwiseXor", "BitwiseAnd", "ShiftExpr", "Sum", "Term"):
            self.assertIn(f"way.in-{level}.is", proof)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", linked).split())

    def test_comparison_operand_is_guarded_by_both_tokens(self):
        source = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        source.write_text(original)
        native_model.comparisons(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", linked).split())
        self.assertIn("comparison.Start state.now pos which result", linked)
        self.assertIn("comparison.Compare source.now state.old state.new pos budget which result", linked)
        proof = self.lib.read_text()
        self.assertIn("known.requires known.compare_second_token.result", proof)
        for end in ("-in_err-budget", "-then-not-at", "-else-compare_operand_start", "-in_err-found", "-else-found", ""):
            clause = f"compare_pair-returns{end}-clause-model known = compare_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("parse_bitwise_or-found.ensures.lookup" in body, end in {"-in_err-found", "-else-found", ""})
            self.assertEqual("parse_bitwise_or-found.ensures.operand" in body, end in {"-in_err-found", "-else-found", ""})
            self.assertEqual("known.compare_operator.ensures.value" in body, not end)

    def test_boolean_chain_preserves_the_single_operand_and_builds_the_full_list(self):
        path = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        path.write_text(original)
        native_model.boolean(self.root)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", path.read_text()).split())
        proof = self.lib.read_text()
        self.assertIn("way.parse_inversion.ensures.prefix", proof)
        self.assertIn("way.parse_conjunction.ensures.logic", proof)
        self.assertEqual(proof.count("known.bool_operand-found.ensures.logic"), 7)
        self.assertEqual(proof.count("known.first_item.ensures.model"), 4)
        self.assertEqual(proof.count("known.borrow-add_list.new"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)

    def test_comparison_entry_uses_the_tail_only_when_the_guard_fails(self):
        path = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        path.write_text(original)
        native_model.comparison_entry(self.root)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", path.read_text()).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_bitwise_or-found.ensures.lookup"), 4)
        self.assertEqual(proof.count("known.parse_bitwise_or-found.ensures.operand"), 4)
        self.assertEqual(proof.count("known.can_skip_comparison.ensures.model"), 2)
        self.assertEqual(proof.count("known.compare_tail.ensures.model"), 1)
        self.assertIn("known.compare.ensures.chain", proof)

    def test_comparison_tail_links_every_exit_including_the_single_pair_shortcut(self):
        path = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        path.write_text(original)
        native_comparisons.compare_tail(self.root, native_model.paths)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", path.read_text()).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_compare_op_bitwise_or_pair.ensures.model"), 7)
        self.assertEqual(proof.count("known.repeat_compare_pair-pairs.ensures.model"), 3)
        self.assertIn("known.can_skip_comparison.ensures.model", proof)
        self.assertIn("known.finish_compare.ensures.model", proof)
        self.assertIn("known.finish_compare-2.ensures.model", proof)

    def test_comparison_loop_advances_both_vectors_and_threads_the_last_parser_state(self):
        for file in ("src/parser/expression.rt", "proofs/Invariants.antt"):
            (self.root / file).write_text((native_model.link.RATTLE / file).read_text())
        native_comparisons.repeat_pairs(self.root, native_model.paths)
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        linked = (self.root / "src/parser/expression.rt").read_text()
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", linked).split())
        inv = (self.root / "proofs/Invariants.antt").read_text()
        self.assertIn("TrackPairs now.args.source.now now.args.state.old now.args.budget now.args.pairs", inv)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.parse_compare_op_bitwise_or_pair-found.ensures.model"), 3)
        self.assertEqual(proof.count("known.loop-found.invariant.1"), 3)
        self.assertIn("ops = known.borrow-push.new", proof)
        self.assertIn("comparators = known.borrow-push-then-end-end.new", proof)

    def test_binary_levels_share_one_loop_without_spending_depth_on_each_operator(self):
        base = native_model.link.RATTLE
        source = self.root / "src/parser/expression.rt"
        original = (base / "src/parser/expression.rt").read_text()
        source.write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((base / "proofs/Invariants.antt").read_text())
        (self.root / "specs").mkdir()
        native_binary.attach(self.root, native_model.paths, native_model.ensure_model, native_model.pattern_signature)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", source.read_text()).split())
        self.assertIn("BinaryTrack now.args.source.now", inv.read_text())
        self.assertEqual(source.read_text().count("ensures binary"), 8)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.binary_more.ensures.binary f"), 6)
        self.assertEqual(proof.count("known.binary_right.ensures.binary f"), 5)
        self.assertEqual(proof.count("known.finish.ensures.model"), 3)
        for tag, _, name, _, _ in native_binary.LEVELS:
            self.assertIn(f"way.in-{tag}.is", proof)
            prefix = f"{name}-returns-in_err-budget-clause-binary"
            self.assertEqual(prefix in proof, name != "bitwise_or_raw")

    def test_unary_recursion_reuses_the_previous_depth(self):
        source = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        source.write_text(original)
        native_model.unary(self.root)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", source.read_text()).split())
        proof = self.lib.read_text()
        self.assertIn("known.parse_comparison.ensures.chain", proof)
        self.assertNotIn("known.parse_comparison.ensures.ordered", proof)
        for child in ("parse_factor", "parse_inversion"):
            self.assertIn(f"way.{child}-found.ensures.prefix", proof)
        for tag in ("Not", "plus", "minus", "invert"):
            self.assertIn(f"ensures.prefix f model.Unary-{tag}-con refl", proof)
        for suffix in ("-in_err-budget", "-then-not-at", "-in_err-found", "-in_err-found-2", "-else-found", ""):
            clause = f"unary-returns{suffix}-clause-prefix known = unary_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.finish.ensures.model" in body, not suffix)

    def test_sign_dispatch_calls_only_the_selected_operator_and_retains_the_fallback(self):
        target = self.root / "fast"
        native_keywords.prepare(target, select_sign=True)
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        fast = (target / path).read_text()
        self.assertIn("const KEYWORDS:", (target / "src/lexer/keywords.rt").read_text())
        self.assertTrue(fast.startswith(original.split("    let found = unary(source, state, pos, budget, Unary::Plus)", 1)[0]))
        self.assertTrue(fast.endswith(original.split("pub(super) fn parse_power(", 1)[1]))
        body = fast.split("pub(super) fn factor_raw(", 1)[1].split("pub(super) fn parse_power(", 1)[0]
        self.assertEqual(body.count("unary(source, state, pos, budget,"), 1)
        self.assertEqual(body.count("parse_power(source, state, pos, budget)"), 2)
        source = self.root / path
        source.write_text(original)
        native_model.unary(self.root, select_sign=True)
        native_model.power(self.root)
        native_keywords.install_sign(self.root)
        self.assertEqual(port_runtime.erase("parser/expression", fast).split(),
                         port_runtime.erase("parser/expression", source.read_text()).split())
        self.assertEqual(source.read_text().count("ensures exhausted"), 2)
        self.assertEqual(self.lib.read_text().count("clause-prefix known = sign_choice "), 4)

    def test_power_retries_factor_only_after_the_double_star(self):
        source = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        source.write_text(original)
        native_model.unary(self.root)
        native_model.power(self.root)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", source.read_text()).split())
        proof = self.lib.read_text()
        self.assertIn("known.parse_power.ensures.power f", proof)
        self.assertIn("known.power_operator.ensures.power", proof)
        for end in ("-in_err-found", "-else-found", "-then-not-at", "-in_err-found-2", "-else-found-2", ""):
            clause = f"power_operator-returns{end}-clause-power known = power_operator_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_await_primary-found.ensures.built", body)
            self.assertEqual("known.parse_factor-found.ensures.prefix" in body, not end or end.endswith("-2"))
            self.assertEqual("known.finish.ensures.model" in body, not end)

    def test_cached_argument_reads_the_expression_entry_only_after_the_initial_guards(self):
        source = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        source.write_text(original)
        native_model.cached_argument(self.root)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", source.read_text()).split())
        self.assertIn("cachedargument.Argument state.now pos budget result", source.read_text())
        proof = self.lib.read_text()
        for suffix in ("-then-at", "-else-memo_get", "-then-at-2", ""):
            clause = f"cached_argument-returns{suffix}-clause-model known = argument_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.memo_get-node.result, known.memo_get-node.ensures.model" in body, suffix != "-then-at")

    def test_optional_matches_preserve_the_child_result_and_state_on_every_path(self):
        cases = (
            ("target", "followed_by_lookahead", "parse_t_lookahead", "Follow", "follow_model"),
            ("lambda", "optional_kwds", "parse_lambda_kwds", "Keywords", "optional_kwds_model"),
        )
        for module, *_ in cases:
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.optional_matches(self.root)
        for module, name, child, model, proof in cases:
            path = f"src/parser/{module}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
            source = "source.now " if module == "lambda" else ""
            self.assertIn(f"optionalmatch.{model} {source}state.old state.new pos budget result", linked)
            for suffix in ("-in_err-found", ""):
                clause = f"{name}-returns{suffix}-clause-model known = {proof}"
                body = self.lib.read_text().split(clause, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.{child}-found.result known.{child}-found.ensures.model", body)

    def test_lambda_param_builds_an_argument_only_on_the_name_path(self):
        for module in ("action", "lambda"):
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.lambda_param(self.root)
        action = (self.root / "src/parser/action.rt").read_text()
        self.assertIn("lambdaparam.Annotated state.old state.new pos annotation end result", action)
        annotated = self.lib.read_text().split("add_annotated_arg-returns-clause-model known = annotated_model", 1)[1]
        self.assertIn("known.node_range-name.ensures.model known.finish.ensures.model", annotated.split("\n\n", 1)[0])
        for module in ("action", "lambda"):
            path = f"src/parser/{module}.rt"
            before = (native_model.link.RATTLE / path).read_text()
            after = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(f"parser/{module}", before).split(),
                             port_runtime.erase(f"parser/{module}", after).split())
        proof = self.lib.read_text()
        self.assertIn("known.node_range-name.ensures.model known.finish.ensures.model", proof)
        for suffix in ("-in_err-descend", "-then-not-at", ""):
            clause = f"parse_lambda_param-returns{suffix}-clause-model known = param_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.add_arg.ensures.model" in body, not suffix)

    def test_lambda_delimiters_keep_the_fallback_state_and_the_double_star_budget(self):
        source = self.root / "src/parser/lambda.rt"
        original = (native_model.link.RATTLE / "src/parser/lambda.rt").read_text()
        source.write_text(original)
        native_model.lambda_follow(self.root)
        self.assertEqual(port_runtime.erase("parser/lambda", original).split(),
                         port_runtime.erase("parser/lambda", source.read_text()).split())
        proof = self.lib.read_text()
        self.assertIn("way.in-Comma.is, way.value-is", proof)
        self.assertIn("way.in-Colon.is, way.value-is", proof)
        self.assertEqual(proof.count("known.follows.ensures.model"), 2)
        for suffix in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
            clause = f"parse_lambda_param_no_default-returns{suffix}-clause-model known = plain_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.borrow-param_then.new" in body, suffix != "-in_err-budget")
            self.assertEqual("known.param_then.ensures.model model.Follow-colon-con" in body, not suffix)
        clause = "parse_lambda_kwds-returns-clause-model known = kwds_model"
        body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
        self.assertIn("known.in_ok-budget.field-0", body)
        self.assertIn("known.parse_lambda_param_no_default.ensures.model", body)

    def test_ordered_imports_consume_depth_and_use_the_first_miss_state(self):
        specs = self.root / "specs"
        specs.mkdir()
        for file, _, _ in native_choices.RULES:
            path = f"src/{file}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_choices.attach(self.root, native_model.paths, native_model.pattern_signature, native_model.choice_evidence)
        generated = (specs / "OrderedCalls.antt").read_text()
        proof = self.lib.read_text()
        for file, name, (first, last) in native_choices.RULES:
            path = f"src/{file}.rt"
            self.assertEqual(port_runtime.erase(file, (native_model.link.RATTLE / path).read_text()).split(),
                             port_runtime.erase(file, (self.root / path).read_text()).split())
            self.assertIn(f"{name}-plan = depth (alt impl.{first} (leaf impl.{last}))", generated)
            self.assertIn(f"equations.{name}-eq_def src s p d k", generated)
            for suffix in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
                clause = f"{name}-returns{suffix}-clause-model known = {name}_model"
                body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
                self.assertEqual(f"known.borrow-{first}.new" in body, suffix != "-in_err-budget")
                self.assertEqual(f"known.{last}.ensures.model" in body, not suffix)

    def test_ordered_actions_reach_the_memoized_simple_statement_and_its_line_end(self):
        for name in ("parser", "parser/statement"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.statement_entry(self.root)
        for name in ("parser", "parser/statement"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        def clause(suffix):
            return proof.split(f"simple_stmt_raw-returns{suffix}-clause-action known =", 1)[1].split("\n\n", 1)[0]

        shortcut = clause("-then-cannot_start_expression")
        self.assertIn("known.keyword_statements.ensures.action", shortcut)
        self.assertNotIn("parse_assignment", shortcut)
        self.assertIn("known.parse_type_alias.ensures.alias", proof)
        self.assertEqual(proof.count("known.if-cannot_start_expression.is"), 8)
        labels = ("parse_assignment-found.ensures.assignment n", "type_alias_statement-found.ensures.action",
                  "expression_statement-found.ensures.value_node n", "keyword_statements-2.ensures.action")
        for index, suffix in enumerate(("", "-2", "-3")):
            for outcome in ("-in_err-found", "-in-Some"):
                path = clause(outcome + suffix)
                self.assertIn(labels[index], path)
                self.assertNotIn(labels[index + 1], path)
        positions = [clause("").index(label) for label in labels]
        self.assertEqual(positions, sorted(positions))
        self.assertEqual(proof.count("way.simple_stmt_raw.ensures.action"), 1)
        self.assertEqual(proof.count("memo_dispatch-found.ensures.action"), 2)
        self.assertIn("way.remember.ensures", proof)
        self.assertIn("known.memoized.ensures.action", proof)

    def test_gathered_statements_check_the_loop_only_after_a_first_hit(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.simple_gathered(self.root)
        self.assertIn("statementitems.Group source.now state.old state.new first.now budget result", source.read_text())
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", source.read_text()).split())
        for suffix in ("-in_err-sequence", "-then-not-at", ""):
            key = f"simple_stmts_gathered-returns{suffix}-clause-action known = statement_group"
            group = self.lib.read_text().split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.first_item.ensures.model", group)
            self.assertIn("known.repeat_separated-sequence.ensures.lines", group)
            self.assertEqual("known.optional-end.ensures.model" in group, suffix != "-in_err-sequence")
            self.assertEqual("known.no_match.ensures.value" in group, suffix == "-then-not-at")
            self.assertEqual("known.matched.ensures.value" in group, not suffix)

    def test_simple_batch_checks_the_single_result_on_every_return_after_descending(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.simple_batch(self.root)
        self.assertIn("batchentry.Simple source.now state.old state.new pos budget result", source.read_text())
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", source.read_text()).split())
        gathered = ("-in_err-simple_stmts_gathered", "-else-simple_stmts_gathered", "")
        for suffix in ("-in_err-budget", "-in_err-parse_simple_stmt", "-else-parse_simple_stmt", "-then-at", *gathered):
            key = f"simple_batch-returns{suffix}-clause-action known = simple_action"
            action = self.lib.read_text().split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_simple_stmt.ensures.action" in action, suffix != "-in_err-budget")
            self.assertEqual("known.at.ensures.value" in action, suffix == "-then-at" or suffix in gathered)
            self.assertEqual("known.simple_stmts_gathered.ensures.action" in action, suffix in gathered)

    def test_match_statement_checks_the_literal_guard_after_spending_depth(self):
        source = self.root / "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / "src/parser/pattern.rt").read_text()
        source.write_text(original)
        native_model.match_start(self.root)
        self.assertIn("matchstart.Checked source.now state.old state.new pos budget result", source.read_text())
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", source.read_text()).split())
        for suffix in ("-in_err-budget", "-then-not-at_soft_keyword", "-in_err-found", "-else-found",
                       "-then-not-at", "-in_err-cases", "-then-not-at-2", "-in_err-cases_list", ""):
            clause = f"parse_match_stmt-returns{suffix}-clause-model known = match_start_model"
            body = self.lib.read_text().split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.at_soft_keyword.ensures.model" in body, suffix != "-in_err-budget")

    def test_match_statement_requires_an_advancing_case_and_dedent_before_allocation(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.match_start(self.root)
        native_model.match_statement(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        for i, path in enumerate(("-in_err-budget", "-then-not-at_soft_keyword", "-in_err-found", "-else-found",
                                  "-then-not-at", "-in_err-cases", "-then-not-at-2", "-in_err-cases_list", "")):
            key = f"parse_match_stmt-returns{path}-clause-action known ="
            term = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_subject_expr-found.ensures.action" in term, i >= 2)
            self.assertEqual("known.repeat_case_block-cases.ensures.action level" in term, i >= 5)
            self.assertEqual("known.after-if-end-first-2.branch" in term, i == 6)
            self.assertEqual("known.add_list-cases_list.ensures.model" in term, i >= 7)
            self.assertEqual("known.finish_solid.ensures.model" in term, i == 8)

    def test_compound_entry_retries_the_next_alternative_only_on_miss(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.compound_guards(self.root)
        native_model.compound_order(self.root)
        native_model.compound_entry(self.root)
        proof = self.lib.read_text()
        enabled = {1: "function_def", 2: "if", 3: "class_def", 4: "with", 5: "for", 6: "try", 7: "while"}
        for child in enabled.values():
            rule = child if child.endswith("_def") else child + "_stmt"
            self.assertIn(f"known.parse_{rule}.ensures.action level", proof)
        paths = {"-in_err-budget": 0, "": 7}
        for index in range(1, 8):
            suffix = f"-{index}" if index > 1 else ""
            for outcome in ("-in_err-found", "-in-Some"):
                paths[outcome + suffix] = index
        for path, last in paths.items():
            key = f"parse_compound_stmt-returns{path}-clause-action known = λ level. enter_compound (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            for index, child in enabled.items():
                self.assertEqual(f"known.compound_{child}-found.ensures.action level" in body, index <= last)
            self.assertEqual("known.parse_match_stmt.ensures.action level" in body, not path)
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", source.read_text()).split())

    def test_with_statement_allocates_items_and_body_before_selecting_the_flavor(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.with_statement(self.root)
        proof = self.lib.read_text()
        paths = ("-in_err-budget", "-else-flavor_at", "-in_err-found", "-else-found",
                 "-in_err-items", "-in_err-body", "")
        for i, path in enumerate(paths):
            key = f"parse_with_stmt-returns{path}-clause-action known = λ level. with_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.with_clauses-found.ensures.action level" in body, i >= 2)
            for index, field in enumerate(("items", "body"), 4):
                self.assertEqual(f"known.add_list-{field}.ensures.model" in body, i >= index)
                self.assertEqual(f"known.in-Some-found.field-0.value.{field}" in body, i >= index)
            self.assertEqual("known.match-flavor.branch" in body, i == 6)
            self.assertEqual("known.finish_solid.ensures.model" in body, i == 6)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_with_clauses_retry_preserves_state_and_skips_a_repeat_at_the_same_end(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.with_clauses(self.root)
        proof = self.lib.read_text()
        exits = ("-in_err-found", "-in_err-found-2", "-in-Some", "-in_err-found-3", "-else-found",
                 "-then-block_was_tried", "-in_err-found-4", "-else-found-2", "")
        for i, path in enumerate(exits):
            key = f"with_clauses-returns{path}-clause-action known = λ level. with_choice_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.with_parenthesised_head-found.ensures.action", body)
            self.assertEqual("known.parse_block-found.ensures.action level" in body, i in (1, 2))
            self.assertEqual("way.parse_block-found.ensures.action level" in body, i >= 3)
            self.assertEqual(body.count("way.state-is, pos, known.with_plain_head-found.ensures.action"), 2 if i >= 3 else 0)
            self.assertEqual("way.block_tried-is, end" in body, i >= 5)
            self.assertEqual(body.count("known.parse_block-found-2.ensures.action level"), 2 if i >= 6 else 0)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_with_retry_compares_the_optional_block_position(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.with_retry(self.root)
        self.assertIn("ensures model { withretry.Tried tried end result }", source.read_text())
        self.assertIn("block_was_tried-returns-clause-model known = tried_model known.args.tried known.args.end",
                      self.lib.read_text())
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_parenthesized_with_checks_delimiters_after_the_optional_comma(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.with_parentheses(self.root)
        proof = self.lib.read_text()
        for path in ("-then-not-at", "-in_err-found", "-else-found", "-then-not-at-2", ""):
            key = f"with_parenthesised_head-returns{path}-clause-action known = with_paren_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.with_items-found.ensures.action" in body, path != "-then-not-at")
            self.assertEqual("λ xs same." in body, path in ("-then-not-at-2", ""))
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_with_items_repeat_from_the_first_hit_and_plain_head_requires_colon(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.with_items(self.root)
        proof = self.lib.read_text()
        for path in ("-in_err-found", "-else-found", "-in_err-sequence", ""):
            key = f"with_items-returns{path}-clause-action known = with_items_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_with_item-found.ensures.action", body)
            self.assertEqual("known.repeat_separated-sequence.ensures.lines context_tag refl contexts" in body,
                             path in ("-in_err-sequence", ""))
        for path in ("-in_err-found", "-else-found", "-then-not-at", ""):
            key = f"with_plain_head-returns{path}-clause-action known = with_plain_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.with_items-found.ensures.action", body)
            self.assertEqual("λ xs same." in body, path in ("-then-not-at", ""))
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_with_item_checks_the_target_boundary_before_using_its_end(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.with_item(self.root)
        proof = self.lib.read_text()
        for path in ("-then-not-at", "-in_err-found", "-else-found", "-then-not-closes", ""):
            key = f"with_item_target-returns{path}-clause-action known = target_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_star_target-found.ensures.targets" in body, path != "-then-not-at")
        for path in ("-in_err-budget", "-in_err-found", "-else-found", "-in_err-found-2", "-else-found-2", ""):
            key = f"parse_with_item-returns{path}-clause-action known = with_item_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_expression-found.ensures.expr" in body, path != "-in_err-budget")
            self.assertEqual("known.with_item_target-found.ensures.action" in body,
                             path in ("-in_err-found-2", "-else-found-2", ""))
            self.assertEqual("known.finish.ensures.model" in body, path == "-else-found-2")
            self.assertEqual("known.finish-2.ensures.model" in body, not path)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_for_statement_threads_the_flavor_target_pair_body_and_else(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.for_loop(self.root)
        proof = self.lib.read_text()
        paths = ("-in_err-budget", "-else-flavor_at", "-in_err-found", "-else-found",
                 "-in_err-found-2", "-else-found-2", "-in_err-found-3", "")
        for i, path in enumerate(paths):
            key = f"parse_for_stmt-returns{path}-clause-action known = λ level. for_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.flavor_at-flavor.ensures.model" in body, i >= 1)
            self.assertEqual("known.after_keyword.ensures.model" in body, i >= 2)
            self.assertEqual("known.for_header-found.ensures.action" in body, i >= 2)
            self.assertEqual("known.parse_block-found.ensures.action level" in body, i >= 4)
            self.assertEqual("known.parse_else_block-found.ensures.action level" in body, i >= 6)
            self.assertEqual("way.finish_for.ensures.model" in body, i == 7)
            self.assertEqual("way.finish_for-in-None.ensures.model" in body, i == 7)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_compound_flavor_distinguishes_plain_async_and_missing_keywords(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.compound_flavor(self.root)
        proof = self.lib.read_text()
        for path in ("-then-at", "-then-at-2", ""):
            self.assertIn(f"flavor_at-returns{path}-clause-model known = flavor_model", proof)
        self.assertIn("flavorprobe.At state.now pos keyword result", source.read_text())
        self.assertIn("flavorprobe.After pos flavor result", source.read_text())
        self.assertIn("after_keyword_model known.args.pos known.args.flavor _ (grind only known.requires)", proof)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_for_header_reads_the_iterable_only_after_targets_and_in(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.for_header(self.root)
        proof = self.lib.read_text()
        early = ("-in_err-found", "-else-found", "-then-not-at")
        for path in (*early, "-in_err-found-2", "-else-found-2", "-then-not-at-2", ""):
            key = f"for_header-returns{path}-clause-action known = for_header_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_star_targets-found.ensures.targets", body)
            self.assertEqual("known.parse_star_expressions-found.ensures.stars" in body, path not in early)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_if_chain_prefers_a_single_elif_and_falls_back_to_else_after_a_miss(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.conditional_statements(self.root)
        proof = self.lib.read_text()
        for path in ("-in_err-found", "-else-found", "-in_err-found-2", "-in-Some", "-in_err-found-3", ""):
            key = f"if_chain-returns{path}-clause-action known = λ level. if_chain_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.branch-found.ensures.action level", body)
            self.assertEqual("known.parse_elif_stmt-found.ensures.action level n" in body,
                             path not in ("-in_err-found", "-else-found"))
            self.assertEqual("known.singleton_seq-orelse.ensures.model" in body, path == "-in-Some")
            self.assertEqual("known.parse_else_block-found.ensures.action level" in body,
                             path in ("-in_err-found-3", ""))
        for name in ("if", "elif"):
            key = f"parse_{name}_stmt-returns-clause-action known = λ level. {name}_model"
            self.assertIn("known.if_chain.ensures.action level n", proof.split(key, 1)[1].split("\n\n", 1)[0])
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_while_statement_preserves_the_header_and_both_else_outcomes(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.while_loop(self.root)
        proof = self.lib.read_text()
        for path in ("-in_err-budget", "-in_err-found", "-else-found", "-in_err-found-2", ""):
            key = f"parse_while_stmt-returns{path}-clause-action known = λ level. while_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.branch-found.ensures.action" in body, path != "-in_err-budget")
            self.assertEqual("known.parse_else_block-found.ensures.action" in body, path in ("-in_err-found-2", ""))
            for finish in ("way.finish_while", "way.finish_while-in-None"):
                self.assertEqual(finish + ".ensures.model" in body, not path)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_try_statement_prefers_finally_then_plain_handlers_then_starred(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.try_statement(self.root)
        proof = self.lib.read_text()
        paths = ("-in_err-budget", "-then-not-at", "-in_err-after", "-in_err-found", "-else-found",
                 "-in_err-found-2", "-in-Some", "-in_err-handlers", "-in_err-tail", "-then-end-end",
                 "-in_err-handlers-2", "-then-end-end-2", "-in_err-tail-2", "")
        for i, path in enumerate(paths):
            key = f"parse_try_stmt-returns{path}-clause-action known = λ level. try_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.forced-after.ensures.model" in body, i >= 2)
            self.assertEqual("known.parse_block-found.ensures.action level" in body, i >= 3)
            self.assertEqual("known.parse_finally_block-found.ensures.action level" in body, i >= 5)
            self.assertEqual("known.repeat_except_block-handlers.ensures.action" in body, i >= 7)
            self.assertEqual("known.repeat_except_star_block-handlers.ensures.action" in body, i >= 10)
            self.assertEqual("known.try_tail-tail.ensures.action" in body, i in (8, 9))
            self.assertEqual("known.try_tail-tail-2.ensures.action" in body, i >= 12)
            self.assertEqual("known.finish_try.ensures.model" in body, i == 6)
            self.assertEqual("known.finish_try-then-end-end.ensures.model" in body, i == 9)
            self.assertEqual("known.finish_try-2.ensures.model" in body, i == 13)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_decorators_require_a_newline_and_a_nonempty_sequence(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.decorators(self.root)
        proof = self.lib.read_text()
        for path in ("-then-not-at", "-in_err-found", "-else-found", "-then-not-at-2", ""):
            key = f"compound-decorator-returns{path}-clause-action known = decorator_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_named_expression-found.ensures.named" in body, path != "-then-not-at")
            self.assertEqual("λ x same." in body, path in ("-then-not-at-2", ""))
        for path in ("-in_err-budget", "-in_err-sequence", "-then-end-pos", ""):
            key = f"parse_decorators-returns{path}-clause-action known = decorators_model"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.repeat_decorator-sequence.ensures.action" in body, path != "-in_err-budget")
            self.assertEqual("known.in_ok-sequence.field-0" in body, path in ("-then-end-pos", ""))
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_gather_loops_extend_only_on_an_advancing_hit(self):
        for file in ("compound", "pattern"):
            path = f"src/parser/{file}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        inv = self.lib.with_name("Invariants.antt")
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.gather_loops(self.root)
        proof = self.lib.read_text()
        for child, entry, arg in (
            ("parse_except_block", "gather.plain (handlers.Input (layers.lines level))", " level"),
            ("parse_except_star_block", "gather.star (handlers.StarInput (layers.lines level))", " level"),
            ("decorator", "decor.program decor.One", ""),
            ("parse_case_block", "caseblocks.program (caseblocks.Input (layers.lines level))", " level"),
        ):
            file = "pattern" if child == "parse_case_block" else "compound"
            prefix = f"parser-{file}-repeat_" + child.removeprefix("parse_")
            self.assertIn(f"gather.Invariant {entry}", inv.read_text())
            for suffix, op in (("loop-found-init", "begin"), ("loop-found-preserved", "keep"),
                               ("returns-in_err-found-clause-action", "exit"), ("returns-clause-action", "exit")):
                body = proof.split(f"{prefix}-{suffix} known = ", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"gather.{op} {entry}", body)
                self.assertEqual(f"known.{child}-found.ensures.action{arg}" in body, op != "begin")
                self.assertEqual("known.seq_extend-items.ensures.model" in body, op == "keep")
                self.assertEqual("known.singleton_seq.ensures.model" in body, op == "keep")
                self.assertEqual("known.after-match-found-2.branch" in body, suffix == "returns-clause-action")
        for file in ("compound", "pattern"):
            path = f"src/parser/{file}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(f"parser/{file}", original).split(),
                             port_runtime.erase(f"parser/{file}", linked).split())

    def test_handler_choice_stops_on_a_hit_or_error_and_only_plain_handlers_can_be_bare(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.handler_choice(self.root)
        proof = self.lib.read_text()
        for rule, prefix, last in (
            ("parse_except_block", "except_", "except_bare"),
            ("parse_except_star_block", "except_star_", "except_star_types"),
        ):
            children = [prefix + "type", prefix + "named"]
            if last == "except_bare":
                children.append("except_types")
            paths = [("-in_err-budget", 0)]
            for index in range(1, len(children) + 1):
                suffix = "" if index == 1 else f"-{index}"
                paths.extend([(case + suffix, index) for case in ("-in_err-found", "-in-Some")])
            for path, count in [*paths, ("", len(children))]:
                key = f"{rule}-returns{path}-clause-action known = λ level. {rule}_action (layers.lines level)"
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                calls = re.findall(r"known\.(except_\w+)(?:-found)?\.ensures\.action level", body)
                self.assertEqual(calls, children[:count] if path else children + [last])
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_handler_name_records_the_name_only_after_the_complete_suffix(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.handler_name(self.root)
        proof = self.lib.read_text()
        for path in ("-in_err-found", "-else-found", "-then-not-at", ""):
            key = f"named_clause-returns{path}-clause-action known = λ level. named_clause_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_expression-found.ensures.expr", body)
            self.assertEqual("known.node_range-name.ensures.model" in body, not path)
            self.assertEqual("known.handler_body.ensures.action level" in body, not path)
        for rule in ("except_named", "except_star_named"):
            for path in ("-then-not-at", ""):
                key = f"{rule}-returns{path}-clause-action known = λ level. {rule}_model (layers.lines level)"
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual("known.named_clause.ensures.action level" in body, not path)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_handler_types_consult_the_memo_after_the_colon_test(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.handler_types(self.root)
        proof = self.lib.read_text()
        self.assertIn("known.memo_get.result known.memo_get.ensures.model", proof)
        for path in ("-in_err-found", "-else-found", "-then-not-at", "-then-expression_ends_at", ""):
            key = f"types_clause-returns{path}-clause-action known = λ level. types_clause_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_expressions-found.ensures.tuple", body)
            self.assertEqual("known.expression_ends_at.ensures.model" in body, path in ("-then-expression_ends_at", ""))
            self.assertEqual("known.handler_body.ensures.action level" in body, not path)
        for rule in ("except_types", "except_star_types"):
            for path in ("-then-not-at", ""):
                key = f"{rule}-returns{path}-clause-action known = λ level. {rule}_model (layers.lines level)"
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual("known.types_clause.ensures.action level" in body, not path)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_handler_prefixes_require_the_second_token_before_entering(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.handler_starts(self.root)
        proof = self.lib.read_text()
        for rule, child in (("except_bare", "handler_body"), ("except_star_type", "type_clause")):
            for path in ("-then-not-at", ""):
                key = f"{rule}-returns{path}-clause-action known = λ level. {rule}_model (layers.lines level)"
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual(f"known.{child}.ensures.action level" in body, not path)
                self.assertEqual("None, None" in body, not path and rule == "except_bare")
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_typed_handler_stores_the_body_only_after_the_colon_and_block(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.handler_body(self.root)
        proof = self.lib.read_text()
        for rule, child, finish, stop in (
            ("handler_body", "parse_block", "finish_solid", "-in_err-body_list"),
            ("type_clause", "parse_expression", "handler_body", "-then-not-at"),
        ):
            for path in ("-in_err-found", "-else-found", stop, ""):
                key = f"{rule}-returns{path}-clause-action known = λ level. {rule}_model (layers.lines level)"
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.{child}-found.ensures.", body)
                self.assertEqual(f"known.{finish}.ensures." in body, not path)
                self.assertEqual("known.add_list-body_list.ensures.model" in body,
                                 rule == "handler_body" and path in (stop, ""))
        for path in ("-then-not-at", ""):
            key = f"except_type-returns{path}-clause-action known = λ level. except_type_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.type_clause.ensures.action level" in body, not path)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_try_tail_requires_a_colon_and_threads_both_optional_blocks(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.clause_blocks(self.root)
        native_model.try_tail(self.root)
        proof = self.lib.read_text()
        for name in ("else_block", "finally_block"):
            for path in ("-in_err-budget", "-then-not-at", "-in_err-after", ""):
                key = f"parse_{name}-returns{path}-clause-action known = λ level. {name}_model (layers.lines level)"
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual("known.forced-after.ensures.model" in body, path in ("-in_err-after", ""))
                self.assertEqual("known.parse_block.ensures.action" in body, not path)
        for path in ("-in_err-found", "-in_err-found-2", ""):
            key = f"try_tail-returns{path}-clause-action known = λ level. try_tail_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_else_block-found.ensures.action level", body)
            self.assertEqual("known.parse_finally_block-found.ensures.action level" in body, path != "-in_err-found")
            self.assertEqual("known.match-found-2.branch" in body, not path)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_branch_checks_the_keyword_test_colon_and_block_in_order(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.branch_header(self.root)
        proof = self.lib.read_text()
        for path in ("-then-not-at", "-in_err-found", "-else-found", "-then-not-at-2",
                     "-in_err-found-2", "-else-found-2", ""):
            key = f"branch-returns{path}-clause-action known = λ level. branch_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_named_expression-found.ensures.named" in body, path != "-then-not-at")
            self.assertEqual("known.parse_block-found.ensures.action" in body,
                             path in ("-in_err-found-2", "-else-found-2", ""))
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_block_checks_indentation_and_tries_the_simple_line_only_after_a_miss(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_model.blocks(self.root)
        proof = self.lib.read_text()
        for path in ("-then-not-at", "-in_err-found", "-else-found", "-then-not-at-2", ""):
            key = f"block_indented-returns{path}-clause-action known = λ level. indented_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_statements-found.ensures.action level" in body, path != "-then-not-at")
        for path in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
            key = f"parse_block-returns{path}-clause-action known = λ level. block_model (layers.lines level)"
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.block_indented-found.ensures.action" in body, path != "-in_err-budget")
            self.assertEqual("known.parse_simple_stmts.ensures.action" in body, not path)
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", source.read_text()).split())

    def test_compound_statements_prove_an_unchanged_miss_for_each_failed_guard(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.compound_guards(self.root)
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", source.read_text()).split())
        children = re.findall(r"let found = compound_(\w+)\(source, state, pos, budget\)\?;", original)
        self.assertEqual(tuple(children), native_model.COMPOUND)
        for arm in children:
            self.assertIn(f"compoundguard.check_{arm} source.now state.old state.new pos budget result",
                          source.read_text())
            for suffix in ("-then-not-at", ""):
                self.assertIn(f"compound_{arm}-returns{suffix}-clause-model known = {arm}_guard", self.lib.read_text())

    def test_compound_order_checks_all_exits_and_the_final_match_statement(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.compound_guards(self.root)
        native_model.compound_order(self.root)
        self.assertIn("compoundorder.Checked source.now state.old state.new pos budget result", source.read_text())
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", source.read_text()).split())
        proof = self.lib.read_text()
        final = proof.split("parse_compound_stmt-returns-clause-model known = compound_model", 1)[1]
        self.assertIn("known.parse_match_stmt.ensures.model", final)
        for i, arm in enumerate(native_model.COMPOUND, 1):
            term = f"known.compound_{arm}-found.ensures.model"
            self.assertIn(term, final)
            for path in ("in_err-found", "in-Some"):
                suffix = f"-{i}" if i > 1 else ""
                marker = f"parse_compound_stmt-returns-{path}{suffix}-clause-model known = compound_model"
                self.assertIn(term, proof.split(marker, 1)[1].split("\n\n", 1)[0])
        source.write_text(original.replace("parse_match_stmt(source,", "compound_if(source,"))
        with self.assertRaisesRegex(ValueError, "ordered calls"):
            native_model.compound_order(self.root)

    def test_statement_lists_convert_every_batch_before_the_two_public_returns(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.statement_lists(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())
        self.assertIn("statementlist.Convert found result", linked)
        proof = self.lib.read_text()
        for suffix in ("-in_err-found", "-else-found", ""):
            self.assertIn(f"statement_list-returns{suffix}-clause-model known", proof)
        for fn, batch in (("parse_statement", "statement_batch"), ("parse_simple_stmts", "simple_batch")):
            body = proof.split(f"{fn}-returns-clause-action known = ", 1)[1].split("\n\n", 1)[0]
            fact = f"known.{batch}.ensures.action"
            if fn == "parse_statement":
                fact = f"({fact} level)"
            self.assertIn(f"known.{batch}.result {fact} known.statement_list.ensures.model", body)

    def test_statement_batch_calls_the_simple_parser_only_on_a_compound_miss(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.statement_batch(self.root)
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", source.read_text()).split())
        for suffix in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
            key = f"statement_batch-returns{suffix}-clause-action known = λ level. statement_under (layers.compound level)"
            action = self.lib.read_text().split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_compound_stmt-found.ensures.model" in action, suffix != "-in_err-budget")
            self.assertEqual("known.parse_compound_stmt-found.ensures.action level" in action, suffix != "-in_err-budget")
            self.assertEqual("known.simple_batch.ensures.action" in action, not suffix)

    def test_ordered_calls_reject_a_swapped_alternative_or_shifted_fallback(self):
        file, name, children = native_choices.RULES[0]
        source = port_runtime.erase(file, (native_model.link.RATTLE / f"src/{file}.rt").read_text())
        with self.assertRaisesRegex(ValueError, "ordered calls"):
            native_choices.check_body(source, name, children[::-1])
        fallback = f"{children[-1]}(source, state, pos, budget)"
        with self.assertRaisesRegex(ValueError, "ordered calls"):
            native_choices.check_body(source.replace(fallback, fallback.replace("pos,", "pos + 1,")), name, children)

    def test_named_import_reads_the_module_range_after_saving_targets(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        native_model.named_import(self.root)
        self.assertEqual(port_runtime.erase("parser/import", original).split(),
                         port_runtime.erase("parser/import", source.read_text()).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known = named_model "), 10)
        self.assertEqual(proof.count("known.node_text_range.ensures.model"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)
        for suffix in ("-in_err-names", "-in_err-level_of", ""):
            clause = f"parser-import-import_from_module-returns{suffix}-clause-model known = named_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.skip_dots-after_dots.ensures.model", body)
            self.assertIn("known.parse_dotted_name-found.ensures.model", body)
            self.assertIn("known.parse_import_from_targets-found.ensures.model", body)
            self.assertIn("known.in-Some-found.field-0.value known.add_list-names.result", body)
            self.assertEqual("known.level_of.ensures.model" in body, suffix != "-in_err-names")

    def test_dots_only_import_requires_progress_and_omits_the_module(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        native_model.relative_import(self.root)
        self.assertEqual(port_runtime.erase("parser/import", original).split(),
                         port_runtime.erase("parser/import", source.read_text()).split())
        proof = self.lib.read_text()
        self.assertIn("empty.if-after_dots-add.is", proof)
        self.assertIn("other.if-after_dots-add.is", proof)
        self.assertNotIn("node_text_range", proof)
        self.assertNotIn("parse_dotted_name", proof)
        self.assertEqual(proof.count("known.if-after_dots-add.is"), 5)
        self.assertEqual(proof.count("known.parse_import_from_targets-found.ensures.model"), 5)
        self.assertEqual(proof.count("subst (ReadLevel known.in_ok-after_dots.field-0.1)"), 2)
        self.assertEqual(proof.count("known.level_of.ensures.model"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)

    def test_name_sequence_loop_replays_the_range_append_and_both_stop_tests(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        invariants = self.lib.with_name("Invariants.antt")
        invariants.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.repeat_name(self.root)
        linked = source.read_text()
        self.assertIn("ensures model { repeatname.Repeat state.now sequence result }", linked)
        self.assertIn("TrackNames now.args.state.now now.args.sequence now.sequence", invariants.read_text())
        proof = self.lib.read_text()
        for key, lemma in (("loop-state-init", "begin_names"), ("loop-state-preserved", "keep_names"),
                           ("returns-then-not-at-clause-model", "end_names")):
            self.assertIn(f"parser-statement-repeat_name-{key} known = {lemma}", proof)
        self.assertIn("known.node_range-range.ensures.model", proof)
        self.assertIn("known.borrow-push.new", proof)
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())

    def test_gathered_names_stores_the_range_sequence_and_keeps_allocation_failures(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.gathered_names(self.root)
        linked = source.read_text()
        self.assertIn("ensures model { gathernames.Gather state.old state.new pos result }", linked)
        proof = self.lib.read_text()
        for path in ("-then-not-at", "-in_err-list", ""):
            self.assertIn(f"gathered_names-returns{path}-clause-model known = gather_model", proof)
        for call in ("node_range-first", "singleton_range", "repeat_name-sequence", "push_identifiers-list"):
            self.assertEqual(proof.count(f"known.{call}.ensures.model"), 2)
        self.assertIn("known.in_err-list.is", proof)
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())

    def test_global_and_nonlocal_handle_depth_miss_and_both_gathered_name_results(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.declarations(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        for kind in ("Global", "Nonlocal"):
            self.assertIn(f"ensures model {{ declarations.{kind} state.old state.new pos budget result }}", linked)
            fn = f"parse_{kind.lower()}_stmt"
            self.assertIn(fn, native_rules.RULES["StatementRule"])
            for path in ("-in_err-descend", "-then-not-at", "-in_err-gathered_names", "-else-gathered_names", ""):
                self.assertIn(f"{fn}-returns{path}-clause-model known = {kind.lower()}_model", proof)
        self.assertEqual(proof.count("known.gathered_names.ensures.model"), 6)
        self.assertEqual(proof.count("known.finish.ensures.model"), 2)
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())

    def test_skip_dots_tracks_position_and_level_through_checked_add(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        invariants = self.lib.with_name("Invariants.antt")
        invariants.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.skip_dots(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser/import", original).split(), port_runtime.erase("parser/import", linked).split())
        self.assertIn("ensures model { skipdots.Skip state.now pos count result }", linked)
        self.assertIn("TrackDots now.args.state.now now.args.pos now.args.count now.at_pos now.dots;", invariants.read_text())
        proof = self.lib.read_text()
        for key in ("loop-state-init", "loop-state-preserved", "returns-else-at-clause-model",
                    "returns-in-None-clause-model"):
            self.assertIn(f"parser-import-skip_dots-{key} known =", proof)
        self.assertEqual(proof.count("known.target-width, known.wide_words.address_space"), 2)
        self.assertEqual(proof.count("way.at-else-at.ensures.value"), 2)

    def test_import_level_links_the_conversion_and_its_overflow_exit(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        native_model.import_level(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser/import", original).split(), port_runtime.erase("parser/import", linked).split())
        self.assertIn("ensures model { importlevel.Read count result }", linked)
        self.assertIn("use level_model, Read as ReadLevel", self.lib.read_text())
        for suffix in ("-else-try_from", ""):
            clause = f"parser-import-level_of-returns{suffix}-clause-model known = level_model known.args.count _"
            self.assertIn(clause, self.lib.read_text())

    def test_import_targets_try_grouped_plain_and_star_in_order(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        native_model.import_targets(self.root)
        self.assertEqual(port_runtime.erase("parser/import", original).split(),
                         port_runtime.erase("parser/import", source.read_text()).split())
        proof = self.lib.read_text()
        for suffix in ("-then-not-at", "-in_err-found", "-else-found", "-then-not-at-2", ""):
            clause = f"targets_parenthesised-returns{suffix}-clause-model known = targets_grouped_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_import_from_as_names-found.ensures.model" in body, suffix != "-then-not-at")
            self.assertEqual("known.optional-after.ensures.model" in body, suffix in ("-then-not-at-2", ""))
        for suffix in ("-in_err-found", "-else-found", "-then-at", ""):
            clause = f"targets_plain-returns{suffix}-clause-model known = targets_plain_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_import_from_as_names-found.ensures.model", body)
            self.assertNotIn("known.optional-after", body)
        calls = ("targets_parenthesised-found", "targets_plain-found", "targets_star")
        for suffix, count in (("-in_err-budget", 0), ("-in_err-found", 1), ("-in-Some", 1),
                              ("-in_err-found-2", 2), ("-in-Some-2", 2), ("", 3)):
            clause = f"parse_import_from_targets-returns{suffix}-clause-model known = import_targets_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual(re.findall(r"known\.(\S+?)\.ensures.model", body), list(calls[:count]))

    def test_star_import_builds_one_alias_and_propagates_node_failure(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        native_model.import_star(self.root)
        self.assertEqual(port_runtime.erase("parser/import", original).split(),
                         port_runtime.erase("parser/import", source.read_text()).split())
        proof = self.lib.read_text()
        for suffix in ("-then-not-at", "-in_err-node", ""):
            clause = f"targets_star-returns{suffix}-clause-model known = targets_star_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            for call in ("node_range", "add_node-node"):
                self.assertEqual(f"known.{call}.ensures.model" in body, suffix != "-then-not-at")
            self.assertEqual("known.in_err-node.is" in body, suffix == "-in_err-node")
            self.assertEqual("known.singleton_seq.ensures.model" in body, not suffix)

    def test_import_statement_stores_the_alias_list_before_finishing(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        native_model.import_statement(self.root)
        self.assertEqual(port_runtime.erase("parser/import", original).split(),
                         port_runtime.erase("parser/import", source.read_text()).split())
        proof = self.lib.read_text()
        for suffix in ("-in_err-budget", "-then-not-at", "-in_err-found", "-else-found", "-in_err-list", ""):
            clause = f"parse_import_name-returns{suffix}-clause-model known = import_statement"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_dotted_as_names-found.ensures.model" in body,
                             suffix not in ("-in_err-budget", "-then-not-at"))
            for fact in ("known.add_list-list.ensures.model", "known.deref.ensures.value"):
                self.assertEqual(fact in body, suffix in ("-in_err-list", ""))
            self.assertEqual("known.finish.ensures.model" in body, not suffix)

    def test_node_shapes_cover_constant_joined_template_and_missing_ids(self):
        original = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(original)
        native_model.node_shapes(self.root)
        linked = self.source.read_text()
        self.assertEqual(port_runtime.erase("parser/action", original).split(),
                         port_runtime.erase("parser/action", linked).split())
        self.assertIn("nodeshape.Classify state.now id result", linked)
        self.assertIn("nodeshape.Template state.now id result", linked)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.widen-index.ensures.value"), 4)
        for fn, branches in (("shape_of", ("-in-Constant", "-in-JoinedStr")), ("template_list", ("-in-TemplateStr",))):
            for suffix in ("-then-index-len", *branches, ""):
                self.assertIn(f"{fn}-returns{suffix}-clause-model known", proof)

    def test_position_reads_distinguish_node_ids_from_token_indices(self):
        names = ("parser/action", "parser/string")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.indexed_positions(self.root)
        for name in names:
            path = f"src/{name}.rt"
            self.assertEqual(port_runtime.erase(name, (native_model.link.RATTLE / path).read_text()).split(),
                             port_runtime.erase(name, (self.root / path).read_text()).split())
        proof = self.lib.read_text()
        self.assertIn("nodetext.Start state.now id result", self.source.read_text())
        self.assertEqual(proof.count("known.widen-index.result known.widen-index.ensures.model"), 2)
        strings = (self.root / "src/parser/string.rt").read_text()
        self.assertIn("nodetext.Interpolation state.now «open» delimiter result", strings)
        self.assertIn("interpolation_model known.args.state.now known.args.«open» known.args.delimiter", proof)
        self.assertIn("text: interpolation_text(state, pos, value.end)", strings)

    def test_dotted_alias_reads_the_node_range_only_after_a_hit(self):
        for name in ("parser/action", "parser/import"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.dotted_alias(self.root)
        for name in ("parser/action", "parser/import"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        for suffix in ("-then-index-len", ""):
            clause = f"node_text_range-returns{suffix}-clause-model known = node_text_model"
            self.assertIn(clause + " known.args.state.now known.args.id _ known.widen-index.result "
                          "known.widen-index.ensures.model", proof)
        for suffix in ("-in_err-budget", "-in_err-found", "-else-found", ""):
            clause = f"parse_dotted_as_name-returns{suffix}-clause-model known = dotted_alias_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.parse_dotted_name-found.ensures.model" in body, suffix != "-in_err-budget")
            for fact in ("node_text_range-range", "alias_after"):
                self.assertEqual(f"known.{fact}.ensures.model" in body, not suffix)

    def test_import_list_passes_the_first_item_to_repetition_without_a_progress_assumption(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        native_model.import_names(self.root)
        self.assertEqual(port_runtime.erase("parser/import", original).split(),
                         port_runtime.erase("parser/import", source.read_text()).split())
        proof = self.lib.read_text()
        for first, lemma in (("parse_import_from_as_name", "names_model"), ("parse_dotted_as_name", "dotted_names_model")):
            for suffix in ("-in_err-budget", "-in_err-found", "-else-found", "-in_err-sequence", ""):
                clause = f"{first}s-returns{suffix}-clause-model known = {lemma}"
                body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
                self.assertEqual(f"known.{first}-found.ensures.model" in body, suffix != "-in_err-budget")
                self.assertNotIn(".ensures.progress", body)
                for fact in ("first_item-start.ensures.model", "repeat_separated-sequence.ensures.model"):
                    self.assertEqual(f"known.{fact}" in body, suffix in ("-in_err-sequence", ""))

    def test_import_alias_uses_the_second_name_range_only_after_a_complete_as_clause(self):
        source = self.root / "src/parser/import.rt"
        original = (native_model.link.RATTLE / "src/parser/import.rt").read_text()
        source.write_text(original)
        native_model.import_alias(self.root)
        self.assertEqual(port_runtime.erase("parser/import", original).split(),
                         port_runtime.erase("parser/import", source.read_text()).split())
        proof = self.lib.read_text()
        for suffix in ("-then-at", ""):
            clause = f"alias_after-returns{suffix}-clause-model known = after_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.node_range.ensures.model" in body, bool(suffix))
            self.assertEqual("known.finish.ensures.model" in body, bool(suffix))
            self.assertEqual("known.finish-2.ensures.model" in body, not suffix)
        for suffix in ("-in_err-descend", "-then-not-at", ""):
            clause = f"parse_import_from_as_name-returns{suffix}-clause-model known = import_name_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.node_range-name.ensures.model" in body, not suffix)
            self.assertEqual("known.alias_after.ensures.model" in body, not suffix)

    def test_soft_words_link_the_whole_span_and_all_three_comparison_exits(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        native_model.soft_words(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", linked).split())
        self.assertIn("softwords.Same source.now range word.now result", linked)
        self.assertIn("softwords.Soft source.now state.now pos word.now result", linked)
        proof = self.lib.read_text()
        for suffix in ("-then-source-word", "-then-sub-len", ""):
            self.assertIn(f"parser-same_text-returns{suffix}-clause-model known = same_model", proof)
        self.assertIn("parser-at_soft_keyword-returns-clause-model known = soft_model", proof)

    def test_keyword_rules_link_every_return_and_keep_the_original_contracts(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.keyword_rules(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        for word in ("pass", "break", "continue"):
            self.assertIn(f"ensures model {{ keywordrules.{word.title()} state.old state.new pos budget result }}", linked)
            self.assertIn(f"statements.Keyword types.Kw{word.title()} (types.Stmt types.tree-Stmt.{word.title()})", linked)
            for path in ("-in_err-descend", "-then-pos-len", "-then-not-matches", ""):
                self.assertIn(f"parser-statement-parse_{word}_stmt-returns{path}-clause-model known = "
                              f"{word}_stmt_model known.args.state.old known.args.state.new known.args.pos known.args.budget _",
                              proof)
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())

    def test_delete_stmt_requires_a_separator_before_writing_the_target_list(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.delete_stmt(self.root)
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", source.read_text()).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known = delete_model "), 7)
        self.assertEqual(proof.count("known.parse_del_targets-found.ensures.gather (ready (grind default_tactic)).0"), 5)
        self.assertEqual(proof.count("known.not-then-not-at.branch"), 2)
        self.assertEqual(proof.count("known.add_list-targets_list.ensures.model"), 4)
        self.assertEqual(proof.count("known.finish.ensures.model"), 2)
        miss = proof.split("parse_del_stmt-returns-then-not-at-2-clause-action known =", 1)[1].split("\n\n", 1)[0]
        self.assertNotIn("add_list", miss)

    def test_keyword_statement_uses_the_same_guard_for_early_misses_and_dispatch(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        signature = "fn starts_keyword_statement(state: &Parser, pos: usize, which: KeywordStatement) -> bool"
        native_model.paths(self.root, "parser/statement", "starts_keyword_statement", signature, "Guards",
                           "Model-statement-starts_keyword_statement", "link-statement-starts_keyword_statement",
                           (), ("state.now", "pos", "which"))
        native_model.keyword_statement(self.root)
        linked = source.read_text()
        self.assertIn("guards.holds-statement-starts_keyword_statement state.now pos which", linked)
        self.assertIn("keywordstatement.Checked source.now state.old state.new pos budget which result", linked)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known = keyword_cases "), 21)
        for n, tag in enumerate(native_choices.KEYWORDS, 1):
            suffix = f"-{n}" if n > 1 else ""
            paths = ("",) if n == len(native_choices.KEYWORDS) else (f"-in-Some{suffix}", f"-in_err-found{suffix}")
            for path in paths:
                key = f"keyword_statements-returns{path}-clause-action known = "
                branch = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual(branch.count(".ensures.action"), n)
                self.assertIn(f".ensures.action model.KeywordStatement-{tag}-con refl", branch)
        for path in ("-then-not-starts_keyword_statement", ""):
            self.assertIn(f"parser-statement-keyword_statement-returns{path}-clause-model known = statement_model",
                          self.lib.read_text())
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())

    def test_lookahead_rules_link_depth_errors_and_keep_the_existing_result_checks(self):
        rules = {"definition": "parse_func_type_comment", "target": "parse_t_lookahead"}
        for module in rules:
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.lookahead_rules(self.root)
        proof = self.lib.read_text()
        for module, name in rules.items():
            path = f"src/parser/{module}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
            self.assertEqual(linked.count("ensures "), original.count("ensures ") + 1)
            for suffix in ("-in_err-descend", ""):
                self.assertIn(f"parser-{module}-{name}-returns{suffix}-clause-model known =", proof)
        self.assertIn("parse_t_lookahead-returns-then-at-clause-model known = look_model", proof)

    def test_augassign_checks_every_preceding_miss_and_the_matching_row(self):
        source = self.root / "src/parser/statement.rt"
        original = (native_model.link.RATTLE / "src/parser/statement.rt").read_text()
        source.write_text(original)
        native_model.augassign(self.root)
        linked = source.read_text()
        self.assertIn("ensures model { augassign.Exact state.old state.new pos result }", linked)
        prefix = "parser-statement-parse_augassign-returns"
        proofs = [line for line in self.lib.read_text().splitlines() if line.startswith(prefix)]
        self.assertEqual(len(proofs), 14)
        for index, line in enumerate(proofs):
            self.assertEqual(line.count("inr ("), index)
            self.assertEqual(line.count("inl ("), int(index < 13))
        self.assertIn("-then-at-13-clause-model", proofs[12])
        self.assertIn("-returns-clause-model", proofs[13])
        self.assertEqual(port_runtime.erase("parser/statement", original).split(),
                         port_runtime.erase("parser/statement", linked).split())

    def test_single_node_rules_use_the_actual_token_kind_range_and_finish(self):
        for module in ("import", "pattern"):
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.single_node(self.root)
        proof = self.lib.read_text()
        for module, rule in (("import", "dotted_name_first"), ("pattern", "match_singleton")):
            path = f"src/parser/{module}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
            for suffix in ("-then-not-at", ""):
                self.assertIn(f"parser-{module}-{rule}-returns{suffix}-clause-model known =", proof)
        self.assertIn("known.dotted_name_node.ensures.model", proof)
        self.assertIn("known.node_range-id.result known.node_range-id.ensures.model known.finish.ensures.model", proof)
        self.assertEqual(proof.count("known.singleton_token.ensures.value"), 2)
        self.assertIn("known.singleton_kind.ensures.value, known.finish.ensures.model", proof)

    def test_prefix_end_checks_the_two_bounds_and_the_letter_test(self):
        source = self.root / "src/parser/string.rt"
        original = (native_model.link.RATTLE / "src/parser/string.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.prefix_end(self.root)
        self.assertEqual(port_runtime.erase("parser/string", original).split(),
                         port_runtime.erase("parser/string", source.read_text()).split())
        self.assertIn("prefixend.End source.now range result", source.read_text())
        loop = invariant.read_text().split("parser-string-prefix_end = record {", 1)[1].split("\n}", 1)[0]
        self.assertIn("now.args.range.start < now.index → now.index ≤ length now.source.now", loop)
        self.assertIn("TrackLetters now.args.source.now now.args.range now.index", loop)
        proof = self.lib.read_text()
        self.assertIn("start_letters known.args.source.now known.args.range", proof)
        self.assertIn("more_letters known.args.source.now known.args.range known.loop-index.index", proof)
        self.assertIn("known.not-then-index-end.branch", proof)
        self.assertIn("inl past_range", proof)
        self.assertIn("inl past_source", proof)
        self.assertIn("way.is_letter.ensures.model", proof)
        self.assertIn("known.is_letter.ensures.model", proof)

    def test_string_kind_searches_only_to_the_verified_prefix_end(self):
        source = self.root / "src/parser/string.rt"
        original = (native_model.link.RATTLE / "src/parser/string.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.prefix_end(self.root)
        native_model.prefix_has(self.root)
        self.assertEqual(port_runtime.erase("parser/string", original).split(),
                         port_runtime.erase("parser/string", source.read_text()).split())
        self.assertIn("prefixhas.Has source.now range lower upper result", source.read_text())
        self.assertIn("prefixhas.Kind source.now range result", source.read_text())
        loop = invariant.read_text().split("parser-string-prefix_has = record {", 1)[1].split("\n}", 1)[0]
        self.assertIn("now.args.range.start ≤ now.index ×", loop)
        self.assertIn("TrackHas now.args.source.now now.args.range now.args.lower now.args.upper now.end now.index", loop)
        proof = self.lib.read_text()
        self.assertIn("known.prefix_end-end.result known.prefix_end-end.ensures.model", proof)
        self.assertIn("skip_has known.args.source.now known.args.range known.args.lower known.args.upper", proof)
        for suffix in ("-then-source-upper", ""):
            clause = f"prefix_has-returns{suffix}-clause-model known = end_has"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.prefix_end-end.result known.loop-index.index known.loop-index.invariant.1", body)
        self.assertIn("known.prefix_has.result known.prefix_has.ensures.model", proof)

    def test_unicode_marker_uses_the_original_source_and_token_range(self):
        source = self.root / "src/parser/string.rt"
        original = (native_model.link.RATTLE / "src/parser/string.rt").read_text()
        source.write_text(original)
        native_model.unicode_marker(self.root)
        self.assertEqual(port_runtime.erase("parser/string", original).split(),
                         port_runtime.erase("parser/string", source.read_text()).split())
        self.assertIn("unicodemarker.Marker source.now range result", source.read_text())
        self.assertIn("unicode_marker-returns-clause-model known = marker_model known.args.source.now known.args.range _",
                      self.lib.read_text())

    def test_string_entry_uses_the_single_token_gate_after_a_cold_lookup(self):
        for name in ("parser", "parser/string"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.string_entry(self.root)
        for name in ("parser", "parser/string"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        for suffix in ("-then-single_string", ""):
            body = proof.split(f"strings_raw-returns{suffix}-clause-model known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.single_string.ensures.model", body)
            self.assertEqual("known.parse_string.ensures.model" in body, bool(suffix))
            self.assertEqual("known.strings_full.ensures.model" in body, not suffix)
        self.assertIn("way.strings_raw.ensures.model", proof)
        self.assertIn("way.memo_dispatch-found.ensures.strings", proof)
        self.assertIn("known.memoized.ensures.strings", proof)

    def test_string_fallback_restarts_templates_only_when_the_first_loop_stalls(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.string_fallback(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/string", original).split(),
                         port_runtime.erase("parser/string", linked).split())
        proof = self.lib.read_text()
        for rule, child in (("strings_full", "repeat_string_part"), ("template_strings", "repeat_tstring")):
            for path in ("-in_err-sequence", "-then-end-pos", ""):
                body = proof.split(f"{rule}-returns{path}-clause-model known =", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.{child}-sequence.ensures.model", body)
                self.assertIn(f"known.{child}-sequence.ensures.emission", body)
                self.assertEqual("known.template_strings.ensures.model" in body, not path and rule == "strings_full")
                self.assertEqual("known.in_err-sequence.is" in body, path == "-in_err-sequence")
                joins = path == "-then-end-pos" and rule == "strings_full"
                templates = not path and rule == "template_strings"
                self.assertEqual("known.no_match.ensures.value" in body, path == "-then-end-pos" and rule == "template_strings")
                self.assertEqual("known.concatenate_strings.ensures.model" in body, joins)
                self.assertEqual("known.concatenate_tstrings.ensures.model" in body, templates)
                self.assertEqual("known.deref.ensures.value" in body, joins or templates)

    def test_string_runs_keep_the_child_comparison_on_push_and_both_exits(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.string_runs(self.root)
        proof = self.lib.read_text()
        for rule, child, variant in (("string_part", "string_part", "Parts"), ("tstring", "parse_tstring", "Templates")):
            name = "parser-string-repeat_" + rule
            loop = invariant.read_text().split(f"{name} = record {{", 1)[1].split("\n}", 1)[0]
            self.assertIn(f"TrackStringRuns{variant} now.args.source.now", loop)
            self.assertIn(f"TrackStringChoice{variant} now.args.source.now", loop)
            for label in ("loop-found-preserved", "returns-in_err-found-clause-emission", "returns-clause-emission"):
                body = proof.split(f"{name}-{label} known =", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.{child}-found.ensures.model", body)
                self.assertEqual("ready.0 ready.1" in body, variant == "Templates")
                self.assertIn(f"_nested_{variant.lower()} ", body)
            self.assertIn("18446744073709551616 - now.sequence.end", loop)
            for label in ("loop-found-preserved", "returns-in_err-found-clause-model", "returns-clause-model"):
                body = proof.split(f"{name}-{label} known =", 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.{child}-found.ensures.opening", body)
                self.assertEqual(f"known.{child}-found.ensures.frame.3.1" in body, variant == "Parts")
                self.assertEqual(f"known.{child}-found.ensures.frame.0" in body,
                                 variant == "Parts" and label == "loop-found-preserved")
                self.assertIn(f"_{variant.lower()} ", body)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/string", original).split(),
                         port_runtime.erase("parser/string", linked).split())

    def test_string_choice_selects_the_local_field_depth_before_trying_a_plain_string(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.string_choice(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for suffix in ("-in_err-found", "-in-Some", ""):
            body = proof.split(f"string_part-returns{suffix}-clause-model known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_fstring-found.ensures.model ready.0 ready.1", body)
            self.assertEqual("known.parse_string.ensures.model" in body, not suffix)

    def test_string_start_passes_a_miss_to_the_plain_string_rule(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.string_start(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/string", original).split(),
                         port_runtime.erase("parser/string", linked).split())
        proof = self.lib.read_text()
        for suffix in ("-in_err-found", "-in-Some", ""):
            body = proof.split(f"string_part-returns{suffix}-clause-opening known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.parse_fstring-found.ensures.opening", body)
            self.assertEqual("known.parse_string.ensures.model" in body, not suffix)
            self.assertEqual("known.parse_string.ensures.opening" in body, not suffix)
        for name in ("parse_fstring", "parse_tstring"):
            body = proof.split(f"{name}-returns-in_err-budget-clause-opening known =", 1)[1].split("\n\n", 1)[0]
            self.assertNotIn("known.at.", body)
            self.assertNotIn("known.tstring_raw.", body)
        self.assertIn("known.tstring_raw.ensures.opening", proof)
        self.assertIn("known.add_literal-node.ensures.model.1", proof)
        self.assertIn("known.parse_string.ensures.opening h ok", proof)

    def test_first_constant_reads_the_first_node_only_for_nonempty_parts(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.first_constant(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.shape_of.ensures.model"), 1)
        self.assertEqual(proof.count("known.element-parts.is"), 1)
        self.assertIn("elim way.in-Joined.is", proof)
        self.assertIn("first_constant-returns-then-is_empty-clause-model", proof)

    def test_constant_concatenation_keeps_a_single_id_or_allocates_from_the_first_kind(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.concatenate_constants(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.element-parts.is"), 1)
        self.assertEqual(proof.count("known.first_constant-kind.ensures.model"), 2)
        self.assertEqual(proof.count("known.node_range-range.ensures.model"), 2)
        self.assertEqual(proof.count("known.add_literal-node.ensures.model"), 2)

    def test_joined_part_scan_selects_both_constant_and_mixed_concatenation(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.joined_parts(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("TrackJoined now.args.state.now now.args.parts.now now.index", invariant.read_text())
        proof = self.lib.read_text()
        self.assertIn("any_joined-loop-index-init known = joinedparts.initial", proof)
        self.assertIn("any_joined-loop-index-preserved known = joinedparts.skip", proof)
        self.assertEqual(proof.count("known.shape_of.ensures.model"), 2)
        self.assertEqual(proof.count("known.any_joined.ensures.model"), 5)
        self.assertEqual(proof.count("known.concatenate_constants.ensures.model"), 1)
        for count, call in enumerate(("finish", "add_list-list", "fold_items-values", "flatten_parts-items"), 1):
            self.assertEqual(proof.count(f"known.{call}.ensures.model"), count)

    def test_string_middle_and_format_spec_use_opposite_field_priorities(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.string_pieces(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for kind in ("f", "t"):
            field = f"parse_{kind}string_replacement_field"
            spec = field if kind == "f" else "parse_tstring_format_spec_replacement_field"
            middle = f"parse_{kind}string_middle-returns"
            format_spec = f"parse_{kind}string_format_spec-returns"

            def body(rule):
                return proof.split(rule + "-clause-model known =", 1)[1].split("\n\n", 1)[0]

            self.assertIn(f"known.{field}-found.ensures.opening", body(middle))
            self.assertIn(f"replacement.choose_{kind}", body(middle))
            self.assertIn(f"known.{field}-found.ensures.model level", body(middle))
            self.assertIn("known.add_constant.ensures.model", body(middle))
            self.assertNotIn("known.add_constant", body(middle + "-in-Some"))
            self.assertIn("known.add_constant.ensures.model", body(format_spec + "-then-at"))
            self.assertIn(f"known.{spec}.ensures.opening", body(format_spec))
            selector = "f" if kind == "f" else "inner"
            self.assertIn(f"replacement.choose_{selector}", body(format_spec))
            self.assertIn(f"known.{spec}.ensures.model level", body(format_spec))
            self.assertNotIn(f"known.{spec}.ensures.opening", body(format_spec + "-then-at"))
        self.assertEqual(proof.count("replacement_field-returns-then-not-at-clause-opening known ="), 3)

    def test_middle_and_format_loops_keep_their_own_piece_rule(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.piece_runs(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for kind in ("f", "t"):
            for name in ("middle", "format_spec"):
                child = f"{kind}string_{name}"
                rule = "repeat_" + ("format_spec" if child == "fstring_format_spec" else child)
                variant = kind.upper() + name.split("_")[0].title()
                key = "parser-string-" + rule
                loop = inv.read_text().split(f"{key} = record {{", 1)[1].split("\n}", 1)[0]
                self.assertIn(f"TrackPieceRuns{variant} now.args.source.now", loop)
                for label in ("loop-found-preserved", "returns-in_err-found-clause-model", "returns-clause-model"):
                    body = proof.split(f"{key}-{label} known =", 1)[1].split("\n\n", 1)[0]
                    self.assertIn(f"known.parse_{child}-found.ensures.model", body)

    def test_string_items_append_the_shape_of_each_node_to_the_supplied_vector(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.string_items(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("TrackItems now.args.state.now now.args.items now.args.nodes.now now.items now.index", inv.read_text())
        proof = self.lib.read_text()
        self.assertIn("known.shape_of.ensures.model", proof)
        self.assertIn("stringitems.begin_items known.args.state.now known.args.items known.args.nodes.now", proof)
        self.assertIn("known.element-nodes.is", proof)
        self.assertIn("known.node_item.ensures.model known.borrow-push.new", proof)
        self.assertIn("known.push.ensures.value", proof)
        self.assertEqual(proof.count("known.loop-index.items known.loop-index.index known.loop-index.invariant"), 2)

    def test_literal_runs_check_the_first_item_and_stop_on_a_nonliteral_or_the_end(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.literal_run(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("LiteralTrack now.args.items.now now.args.from now.end", inv.read_text())
        proof = self.lib.read_text()
        self.assertIn("literalrun.start_run known.args.items.now known.args.from", proof)
        self.assertIn("literalrun.next_literal", proof)
        self.assertEqual(proof.count("is_some.ensures.value"), 2)
        self.assertIn("known.not-then-end-len.branch", proof)
        self.assertIn("way.run_end_loop.ensures.model", proof)

    def test_all_empty_reads_the_flag_only_inside_the_supplied_range(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.empty_items(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("EmptyTrack now.args.items.now now.args.from now.args.to now.index", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.loop-index.invariant known.requires"), 3)
        self.assertEqual(proof.count("known.if-not-empty.is"), 2)
        self.assertIn("emptyitems.begin_empty known.args.items.now known.args.from known.args.to", proof)
        self.assertIn("emptyitems.keep_empty", proof)

    def test_fold_run_compares_early_pushes_empty_runs_and_both_allocation_outcomes(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.fold_run(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.ranges.values-facts.0"), 5)
        self.assertEqual(proof.count("known.all_empty.ensures.model"), 4)
        self.assertEqual(proof.count("known.add_literal-merged.ensures.model.0"), 2)
        self.assertEqual(proof.count("known.match-literal-2.branch"), 2)

    def test_fold_items_passes_the_current_state_and_prefix_through_each_run(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.fold_items(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("TrackFold now.args.state.old now.args.items.now now.state.old now.values now.index", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.loop-index.invariant.1"), 3)
        self.assertEqual(proof.count("known.run_end-end.ensures.model known.fold_run-values.ensures.model"), 2)
        self.assertIn("known.fold_run-values.ensures.frame", proof)
        self.assertIn("folditems.fail_fold", proof)
        self.assertIn("folditems.finish_fold", proof)

    def test_fill_lists_keeps_the_partial_arena_on_overflow(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.fill_lists(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("TrackFill now.args.state.old now.args.filler now.args.count now.state.old now.index", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.loop-index.invariant.1"), 3)
        self.assertEqual(proof.count("known.end-state"), 2)
        self.assertIn("filllists.keep_fill", proof)
        self.assertIn("known.wide_words.address_space", proof)

    def test_room_for_follows_both_writes_only_when_the_combined_length_overflows(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.room_for(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.fill_lists.ensures.model"), 3)
        self.assertEqual(proof.count("known.fill_lists-2.ensures.model"), 2)
        self.assertEqual(proof.count("known.not-then-extra-capacity.branch"), 3)
        self.assertIn("known.borrow-fill_lists.new", proof)

    def test_template_part_reserves_for_the_selected_sequence_before_converting_nodes(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.template_part(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("way.singleton_seq-nodes.ensures.model"), 2)
        self.assertEqual(proof.count("way.list_items-nodes.ensures.model"), 2)
        self.assertEqual(proof.count("known.room_for.ensures.model"), 2)
        self.assertEqual(proof.count("known.nodes_items.ensures.model"), 1)

    def test_collection_loops_thread_the_selected_part_and_stop_at_the_first_error(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.collect_parts(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("collectparts.Track collectparts.items collectparts.template now.args.state.old now.args.parts.now", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.element-parts.is known.template_part_items-items.ensures.model"), 2)
        self.assertIn("known.template_part_items-items.ensures.frame", proof)
        self.assertIn("collectparts.TrackFlat now.args.source.now now.args.state.old now.args.parts.now", inv.read_text())
        self.assertEqual(proof.count("known.part_items-items.ensures.model src s v x input"), 2)
        self.assertIn("known.part_items-items.ensures.frame", proof)
        self.assertIn("collectparts.TrackValues now.args.source.now now.args.state.old now.args.nodes.now now.args.raw",
                      inv.read_text())
        self.assertEqual(proof.count("known.node_values-values.ensures.model src s v x input"), 2)
        self.assertIn("known.node_values-values.ensures.frame", proof)
        for step in ("begin_parts", "keep_part", "fail_part", "end_parts"):
            self.assertIn(f"collectparts.{step} collectparts.items collectparts.template", proof)
            self.assertIn(f"collectparts.{step} collectparts.items (collectparts.flat src)", proof)
            self.assertIn(f"collectparts.{step} collectparts.nodes (collectparts.joined src known.args.raw)", proof)

    def test_template_join_links_each_fallible_call_and_finishes_only_after_storage(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.template_join(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.template_items-items.ensures.model"), 4)
        self.assertEqual(proof.count("known.fold_items-values.ensures.model"), 3)
        self.assertEqual(proof.count("known.add_list-list.ensures.model"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)
        self.assertEqual(proof.count("known.end-state"), 3)

    def test_continuation_width_observes_the_range_end_before_reading_after_cr(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.continuation_width(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.requires known.element-source.value known.element-source.is"), 4)
        self.assertEqual(proof.count("known.element-source-2.value"), 3)
        self.assertIn("known.after-if-add-end.branch", proof)
        self.assertIn("rest.not-then-add-end-2.branch", proof)

    def test_text_empty_skips_only_nonzero_widths_and_compares_raw_ranges_directly(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.text_is_empty(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("TrackText now.args.source.now now.args.range now.args.raw now.index", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.continuation_width-width.ensures.model"), 2)
        self.assertEqual(proof.count("known.if-width-eq0.is"), 2)
        self.assertIn("returns-then-raw-clause-model", proof)
        self.assertIn("emptytext.keep_text", proof)

    def test_string_content_accounts_for_the_prefix_and_both_delimiters(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.content_range(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.prefix_end-open.ensures.model"), 3)
        self.assertEqual(proof.count("known.element-source.is"), 2)
        self.assertEqual(proof.count("known.after-if-room-ge6.triple"), 2)
        self.assertIn("known.after-if-end-len-2.branch", proof)

    def test_part_items_keeps_plain_emptiness_separate_from_node_conversion(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.part_items(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertIn("known.content_range.ensures.model known.text_is_empty.ensures.model", proof)
        self.assertEqual(proof.count("known.shape_of.ensures.model"), 4)
        self.assertIn("way.plain_is_empty-empty.ensures.model", proof)
        self.assertIn("way.nodes_items.ensures.model", proof)
        self.assertIn("way.node_item.ensures.model", proof)
        self.assertEqual(proof.count(".in_err-room_for"), 6)

    def test_string_edges_use_their_own_token_kind_comparisons(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.string_edges(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        for edge in ("start", "end"):
            self.assertIn(f"stringedges.{edge.title()} kind result", linked)
            self.assertIn(f"is_string_{edge}-returns-clause-model known = string_{edge}_model known.args.kind",
                          self.lib.read_text())

    def test_openers_link_the_bounded_probe_and_lazy_preparation(self):
        source = self.root / "src/parser/string.rt"
        original = (native_model.link.RATTLE / "src/parser/string.rt").read_text()
        source.write_text(original)
        self.lib.write_text((native_model.link.RATTLE / "proofs/Lib.antt").read_text())
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.openers(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser/string", original).split(),
                         port_runtime.erase("parser/string", linked).split())
        self.assertIn("openers.Wide tokens.now pos result", linked)
        self.assertIn("openers.Openers tokens.now result", linked)
        self.assertIn("ensures exact { result ≡ context.table tokens.now }", linked)
        self.assertIn("ensures cache { context.Prepared state.old state.new }", linked)
        self.assertIn("openers.Prepared state.old pos state.new", linked)
        self.assertIn("WalkWide now.tokens.now now.args.pos now.i", inv.read_text())
        self.assertIn("context.Walk now.tokens.now now.i now.top now.openers ×\n"
                      "      WalkOpeners now.tokens.now now.i now.top now.openers", inv.read_text())
        proof = self.lib.read_text()
        self.assertIn("context.begin known.args.tokens.now),\n      begin_openers", proof)
        self.assertIn("kept, next,\n      more_openers", proof)
        self.assertIn("known.element-tokens.value known.loop-i.invariant.3", proof)
        self.assertIn("known.loop-i.openers known.loop-i.invariant.4", proof)
        self.assertIn("context.finish known.args.tokens.now", proof)
        self.assertIn("known.loop-i.top known.loop-i.invariant.4", proof)
        for function in ("has_wide_format", "string_openers"):
            for label in ("loop-i-init", "loop-i-preserved", "returns-clause-model"):
                self.assertEqual(1, proof.count(f"parser-string-{function}-{label} known ="))
        for branch in ("pos-len", "is_string_start", "is_string_end"):
            self.assertEqual(1, proof.count(f"has_wide_format-returns-then-{branch}-clause-model known ="))
        self.assertIn("prepare_format-returns-clause-model known = prepare_model", proof)
        self.assertIn("skip.not-then-is_empty.branch", proof)
        self.assertIn("way.is_string_end.ensures.model", proof)

    def test_enclosing_raw_tracks_both_the_reverse_cursor_and_nesting_depth(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.enclosing_raw(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("RawTrack now.args.source.now now.args.state.now now.args.pos now.index now.depth", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.loop-index.index known.loop-index.depth known.loop-index.invariant.1"), 3)
        self.assertEqual(proof.count("known.prefix_has.ensures.model"), 1)
        self.assertIn("known.if-is_string_end.branch", proof)
        self.assertIn("rest.if-is_string_start.branch", proof)

    def test_format_raw_selects_the_indexed_token_or_the_backward_scan(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.format_raw(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("formatraw.Raw source.now state.now pos result", linked)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.element-value.value"), 2)
        self.assertEqual(proof.count("known.prefix_has.ensures.model"), 1)
        self.assertEqual(proof.count("known.enclosing_raw.ensures.model"), 1)

    def test_string_escape_uses_the_range_limit_and_preserves_the_named_flag(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.escape_end(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("escapeend.Escape source.now index end raw named result", linked)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.args.end known.args.raw known.args.named _ known.requires"), 4)
        self.assertEqual(proof.count("known.element-source.value"), 3)
        self.assertIn("escape_end-returns-then-source-eq123-clause-model", proof)

    def test_pair_step_distinguishes_named_closing_braces_and_escaped_bytes(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pair_step(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.requires known.element-source.value known.element-source.is"), 4)
        self.assertEqual(proof.count("known.is_brace.ensures.model"), 3)
        self.assertEqual(proof.count("known.escape_end-next.ensures.model"), 1)
        self.assertIn("known.if-sub-ge2.branch", proof)

    def test_string_trimming_uses_the_last_scanned_boundary_and_tests_the_suffix(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.string_trim(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("LastTrack now.args.source.now now.args.range now.args.raw now.scan", inv.read_text())
        proof = self.lib.read_text()
        for call in ("pair_step-scan", "last_pair_end-last", "text_is_empty", "trimmed_range-range"):
            self.assertIn(f".{call}.ensures.model", proof)

    def test_piece_count_tracks_both_scanned_pieces_and_the_last_tail(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.piece_count(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("now.args.raw now.scan now.start now.count", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("pieces_added_model known.args.total known.args.extra"), 2)
        self.assertIn("known.pair_step-scan.ensures.model", proof)
        self.assertIn("known.after-if-start-end.branch", proof)
        self.assertIn("known.if-last-start.branch", proof)

    def test_text_pieces_counts_constants_but_discards_the_total_on_other_shapes(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.text_pieces(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        self.assertIn("PiecesTrack now.args.source.now now.args.state.now now.args.nodes.now now.args.raw", inv.read_text())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.shape_of.ensures.model"), 2)
        self.assertEqual(proof.count("known.piece_count.ensures.model"), 1)
        self.assertEqual(proof.count("known.pieces_added-total.ensures.model"), 1)
        self.assertIn("known.in-Joined.is", proof)

    def test_node_values_follows_empty_trimmed_joined_and_other_nodes(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.node_values(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.shape_of.ensures.model"), 6)
        self.assertIn("way.trimmed_literal.ensures.model", proof)
        self.assertIn("known.add_literal.ensures.model.0", proof)
        self.assertIn("way.list_items-more.ensures.model", proof)
        self.assertIn("way.seq_extend.result", proof)

    def test_string_displays_use_the_returned_sequence_and_stop_before_failed_writes(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.string_display(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for name, child in (("parse_fstring", "repeat_fstring_middle"), ("tstring_raw", "repeat_tstring_middle")):
            prefix = f"parser-string-{name}-returns"
            failure = proof.split(f"{prefix}-in_err-values-clause-model known = ")[1].split("\n\n")[0]
            self.assertIn(f"known.{child}-sequence.ensures.model level", failure)
            self.assertIn("known.prefix_has-raw.ensures.model", failure)
            self.assertIn("known.joined_values-values.ensures.model", failure)
            self.assertNotIn("known.add_list-list", failure)
            done = proof.split(f"{prefix}-clause-model known = ")[1].split("\n\n")[0]
            self.assertIn("known.add_list-list.ensures.model", done)
            self.assertIn("known.finish.ensures.model", done)
        self.assertIn("known.tstring_raw.ensures.model level", proof)


    def test_format_specs_share_the_piece_threshold_and_thread_the_folded_items(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.full_format(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for kind in ("f", "t"):
            prefix = f"parser-string-parse_{kind}string_full_format_spec-returns"
            failure = proof.split(f"{prefix}-in_err-sequence-clause-model known = ")[1].split("\n\n")[0]
            self.assertNotIn("prepare_format", failure)
            literal = proof.split(f"{prefix}-then-text_pieces-ge2-clause-model known = ")[1].split("\n\n")[0]
            child = "repeat_format_spec" if kind == "f" else "repeat_tstring_format_spec"
            joined = proof.split(f"{prefix}-clause-model known = ")[1].split("\n\n")[0]
            for path in (literal, joined):
                prepared = path.index("known.borrow-prepare_format.new, known.prepare_format.ensures.model")
                self.assertLess(path.index(f"known.{child}-sequence.ensures.model level"), prepared)
                self.assertLess(prepared, path.index("known.format_raw-raw.ensures.model"))
            self.assertIn("known.node_range-range.ensures.model", literal)
            self.assertIn("known.add_literal-node.ensures.model.0", literal)
            self.assertNotIn("known.joined_values-nodes", literal)
            for call in ("text_pieces", "joined_values-nodes", "nodes_items-items",
                         "fold_items-values", "add_list-list", "finish"):
                self.assertIn(f"known.{call}.ensures.model", joined)


    def test_field_helpers_keep_explicit_conversions_and_format_offsets_separate(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.field_info(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        for model in ("First", "After", "Code", "End"):
            self.assertIn(f"fieldinfo.{model} source.now", linked)
        proof = self.lib.read_text()
        body = proof.split("parser-string-conversion_at-returns-clause-model known = ")[1].split("\n\n")[0]
        self.assertIn("hit.conversion_letter.result", body)
        self.assertIn("hit.conversion_letter.ensures.model", body)
        self.assertIn("way.node_start.result", proof)
        self.assertIn("way.match-format.branch", proof)
        self.assertIn("known.args.close known.args.field.now", proof)


    def test_debug_pair_keeps_text_before_interpolation_and_stops_at_each_failed_write(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.debug_pair(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for branch, count in (("-in_err-constant", 0), ("-in_err-list", 3), ("-in_err-joined", 4), ("", 4)):
            key = f"parser-string-debug_pair-returns{branch}-clause-model known = "
            body = proof.split(key)[1].split("\n\n")[0]
            self.assertIn("known.debug_end-stop.ensures.model", body)
            for i, call in enumerate(("singleton_seq-rest", "seq_insert_in_front-values", "add_list-list",
                                      "add_with_range-joined")):
                self.assertEqual(f"known.{call}.ensures.model" in body, i < count)


    def test_build_fields_only_add_debug_text_after_the_value_node_succeeds(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.build_fields(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for name, node, debug in (("field", "formatted", "debug_end-stop"),
                                  ("interpolation", "interpolation", "debug_pair")):
            prefix = f"parser-string-build_{name}-returns"
            for branch in (f"-in_err-{node}", "-then-not-debug", ""):
                key = f"{prefix}{branch}-clause-model known = "
                body = proof.split(key)[1].split("\n\n")[0]
                self.assertIn("known.conversion_code-conversion.ensures.model", body)
                self.assertIn(f"known.add_node-{node}.ensures.model", body)
                self.assertEqual(f"known.{debug}.ensures.model" in body, not branch)


    def test_replacement_fields_select_the_builder_only_after_the_closing_brace(self):
        path = "src/parser/string.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.replacement_fields(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        proof = self.lib.read_text()
        for rule in ("fstring", "tstring", "tstring_format_spec"):
            prefix = f"parser-string-parse_{rule}_replacement_field-returns"
            missing = proof.split(f"{prefix}-then-not-at-2-clause-model known = ")[1].split("\n\n")[0]
            self.assertNotIn("known.build_", missing)
            full = proof.split(f"{prefix}-clause-model known = ")[1].split("\n\n")[0]
            self.assertIn("known.parse_annotated_rhs-found.ensures.emission", full)
            self.assertIn("known.parse_fstring_conversion-found.ensures.model", full)
            self.assertIn(f"known.parse_{rule[0]}string_full_format_spec-found.ensures.model level", full)
            self.assertEqual("known.interpolation_text.ensures.model" in full, rule == "tstring")
            self.assertEqual("known.build_field.ensures.model" in full, rule != "tstring")


    def test_string_node_composes_both_token_reads_with_the_actual_allocation_result(self):
        source = self.root / "src/parser/string.rt"
        original = (native_model.link.RATTLE / "src/parser/string.rt").read_text()
        source.write_text(original)
        native_model.string_node(self.root)
        self.assertEqual(port_runtime.erase("parser/string", original).split(),
                         port_runtime.erase("parser/string", source.read_text()).split())
        self.assertIn("stringnode.Parse source.now state.old state.new pos budget result", source.read_text())
        proof = self.lib.read_text()
        for suffix in ("-in_err-descend", "-then-not-at", "-in_err-node", ""):
            clause = f"parse_string-returns{suffix}-clause-model known = string_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            allocates = suffix in ("-in_err-node", "")
            self.assertEqual("known.element-value.is" in body, allocates)
            for name in ("string_kind-kind", "unicode_marker", "add_literal-node"):
                self.assertEqual(f"known.{name}.result, known.{name}.ensures.model" in body, allocates)

    def test_float_mark_tracks_the_loop_from_the_original_start_on_both_returns(self):
        source = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(source)
        self.lib.write_text((native_model.link.RATTLE / "proofs/Lib.antt").read_text())
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.float_mark(self.root)
        self.assertEqual(port_runtime.erase("parser/action", source).split(),
                         port_runtime.erase("parser/action", self.source.read_text()).split())
        self.assertIn("floatmark.Mark source.now start end result", self.source.read_text())
        self.assertIn("result ≡ numeric.marked source.now start end", self.source.read_text())
        self.assertIn("numeric.Track now.args.source.now now.args.start now.args.end now.index ×", invariant.read_text())
        self.assertIn("TrackMark now.args.source.now now.args.start now.args.end now.index", invariant.read_text())
        proof = self.lib.read_text()
        for role, branch in (("init", "initial"), ("preserved", "skip")):
            goal = f"has_float_mark-loop-index-{role} known ="
            self.assertEqual(1, proof.count(goal))
            body = proof.split(goal, 1)[1].split("\n\n", 1)[0]
            self.assertIn(f"{branch} known.args.source.now", body)
            if role == "preserved":
                self.assertIn("numeric.skip", body)
                self.assertIn("known.loop-index.invariant.0", body)
                self.assertIn("known.loop-index.invariant.1", body)
        for suffix in ("-then-byte-eq69", ""):
            native = f"has_float_mark-returns{suffix}-clause-exact known ="
            self.assertEqual(1, proof.count(native))
            self.assertIn("known.loop-index.invariant.0", proof.split(native, 1)[1].split("\n\n", 1)[0])
            clause = f"has_float_mark-returns{suffix}-clause-model known = mark_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.loop-index.index known.loop-index.invariant.1", body)

    def test_number_kind_distinguishes_leading_zero_and_float_mark_branches(self):
        source = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(source)
        native_model.numeric_kind(self.root)
        linked = self.source.read_text()
        self.assertEqual(port_runtime.erase("parser/action", source).split(),
                         port_runtime.erase("parser/action", linked).split())
        self.assertIn("numerickind.Number source.now range result", linked)
        proof = self.lib.read_text()
        early = ("-then-end-len", "-then-last-eq74", "-then-base-eq66")
        leading = ("-then-only_zeros", "-then-source-eq48")
        decimal = ("-then-has_float_mark", "")
        for suffix in (*early, *leading, *decimal):
            clause = f"number_kind-returns{suffix}-clause-model known = kind_model"
            self.assertEqual(1, proof.count(clause))
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.only_zeros.ensures.model" in body, suffix in leading)
            self.assertEqual("known.has_float_mark.ensures.model" in body, suffix in decimal)

    def test_linked_models_do_not_replace_native_specs(self):
        root = native_model.link.RATTLE
        models = {p.name for p in (root / "linked").glob("*.antt")}
        specs = {p.name for p in (root / "specs").glob("*.antt")}
        self.assertIn("NumberNodes.antt", models)
        self.assertIn("Numbers.antt", specs)
        self.assertFalse(models & specs)

    def test_number_rules_only_construct_constants_on_a_number_token(self):
        for module in ("action", "pattern"):
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.numbers(self.root)
        for module in ("action", "pattern"):
            path = f"src/parser/{module}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(f"parser/{module}", original).split(),
                             port_runtime.erase(f"parser/{module}", linked).split())
        proof = self.lib.read_text()
        self.assertIn("known.node_range-range.ensures.model known.number_kind-kind.ensures.model "
                      "known.push_constant.ensures.model", proof)
        for kind in ("real", "imaginary"):
            for suffix in ("-in_err-descend", "-then-not-at", ""):
                clause = f"parse_{kind}_number-returns{suffix}-clause-model known = {kind}_model"
                body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
                self.assertEqual("known.add_number.ensures.model" in body, not suffix)

    def test_keyword_lookup_uses_the_classification_of_each_return(self):
        source = self.root / "src/lexer/keywords.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/keywords.rt").read_text()
        source.write_text(original)
        native_model.keyword_lookup(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/keywords", original).split(),
                         port_runtime.erase("lexer/keywords", linked).split())
        self.assertEqual(linked.count("keywordlookup.Keyword source.now start end result"), 1)
        proof = self.lib.read_text()
        for suffix in ("-then-not-matches", ""):
            clause = f"lexer-keywords-keyword-returns{suffix}-clause-"
            body = proof.split(clause + "model known = keyword_model ", 1)[1].split("\n\n", 1)[0]
            self.assertIn(clause + "classification known", body)

    def test_keyword_slots_keep_every_spelling_and_compare_the_interior(self):
        source = (native_model.link.RATTLE / "specs/Keywords.antt").read_text()
        rows = native_keywords.slots(source)
        self.assertEqual(len(rows), 128)
        words = {raw[:n]: tag for n, tag, raw in rows if n}
        self.assertEqual(len(words), 35)
        for i, (n, tag, raw) in enumerate(rows):
            self.assertEqual(len(raw), 8)
            self.assertEqual(raw[n:], bytes(8 - n))
            if not n:
                self.assertEqual(tag, "Name")
                continue
            self.assertEqual((raw[0] + raw[n - 1] + 19 * n) % 128, i)
            for j in range(1, n - 1):
                other = raw[:j] + b"_" + raw[j + 1:n]
                self.assertEqual((other[0] + other[-1] + 19 * n) % 128, i)
                self.assertNotEqual(other, raw[:n])
                self.assertNotIn(other, words)
        for word, error in (("Fnose", "collision"), ("a", "length"), ("False", "collision")):
            changed = source.replace('(codes "and",', f'(codes "{word}",')
            with self.assertRaisesRegex(ValueError, error):
                native_keywords.certificate(changed)

    def test_table_package_keeps_contracts_and_limits_changes_to_keyword_lookup(self):
        base = native_model.link.RATTLE
        target = self.root / "table"
        native_keywords.prepare(target)
        with self.assertRaises(FileExistsError):
            native_keywords.prepare(target)

        def files(root):
            return {p.relative_to(root) for p in (root / "src").rglob("*.rt")}

        self.assertEqual(files(base), files(target))
        changed = [p for p in files(base) if (base / p).read_bytes() != (target / p).read_bytes()]
        self.assertEqual(changed, [Path("src/lexer/keywords.rt")])
        original = (base / changed[0]).read_text()
        fast = (target / changed[0]).read_text()
        self.assertTrue(fast.startswith(original.split("    match source[start] {", 1)[0]))
        self.assertEqual(original.split("#[cfg(test)]", 1)[1], fast.split("#[cfg(test)]", 1)[1])
        self.assertEqual(fast.count("    (0, TokenKind::Name,"), 93)
        self.assertIn("if source[start + i] != hit.2[i]", fast)
        proofs = (target / "proofs/Lib.antt").read_text()
        self.assertEqual(proofs.count("resolve (lexer-keywords-KEYWORDS-value {𝓁}) checked_slots"), 3)
        self.assertNotIn("lexer-keywords-word_is", proofs)
        self.assertIn("pub lexer-encoding-names_utf8-loop-pos-init {", proofs)
        self.assertIn("pub lexer-encoding-names_utf8-loop-pos-preserved {", proofs)
        native_model.keyword_lookup(target, table=True)
        self.assertEqual(port_runtime.erase("lexer/keywords", fast).split(),
                         port_runtime.erase("lexer/keywords", (target / changed[0]).read_text()).split())
        linked = (target / "proofs/Lib.antt").read_text()
        for suffix in ("-then-not-matches", "-then-from-len", "-then-source-hit", ""):
            clause = f"lexer-keywords-keyword-returns{suffix}-clause-"
            body = linked.split(clause + "model known = keyword_model ", 1)[1].split("\n\n", 1)[0]
            self.assertIn(clause + "classification known", body)

    def test_signed_rules_negate_only_the_successful_operand_after_minus(self):
        source = self.root / "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / "src/parser/pattern.rt").read_text()
        source.write_text(original)
        native_model.signed_numbers(self.root)
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", source.read_text()).split())
        proof = self.lib.read_text()
        for fn, first, second in (
            ("negated_number", (), ("-in_err-found", "-else-found", "")),
            ("parse_signed_real_number", ("-in_err-budget", "-in_err-found", "-in-Some"),
             ("-in_err-found-2", "-else-found", "")),
        ):
            for suffix in (*first, "-then-not-at", *second):
                clause = f"pattern-{fn}-returns{suffix}-clause-model known = "
                body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
                self.assertEqual("known.negate.ensures.model" in body, not suffix)
                self.assertEqual("known.add_number-found.ensures.model" in body, not first and suffix in second)
                self.assertEqual("known.parse_real_number-found-2.ensures.model" in body,
                                 bool(first) and suffix in second)
        self.assertEqual(proof.count("known.negated_number.ensures.model"), 1)
        for suffix in ("-in_err-found", "-else-found", "-then-at", ""):
            clause = f"pattern-signed_number_alone-returns{suffix}-clause-model known = alone_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.borrow-parse_signed_number.new", body)
            self.assertIn("known.parse_signed_number-found.ensures.model", body)
            self.assertEqual("known.in-Some.field-0" in body, suffix in ("-then-at", ""))

    def test_closed_patterns_dispatch_only_after_a_fresh_lookup_and_retry_in_order(self):
        for name in ("parser", "parser/pattern"):
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.pattern_entry(self.root)
        for name in ("parser", "parser/pattern"):
            path = f"src/{name}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())
        proof = self.lib.read_text()
        self.assertIn("way.closed_pattern_raw.ensures.model level", proof)
        self.assertIn("known.parse_group_pattern-found.ensures.edge level", proof)
        self.assertIn("known.parse_sequence_pattern-found.ensures.display level", proof)
        self.assertIn("known.parse_mapping_pattern-found.ensures.model level", proof)
        self.assertIn("known.parse_class_pattern.ensures.model level", proof)
        self.assertEqual(proof.count("memo_dispatch-found.ensures.patterns"), 2)
        self.assertIn("known.memoized.ensures.patterns level refl", proof)
        names = ("literal", "capture", "wildcard", "value", "group", "sequence", "mapping", "class")
        for index in range(len(names)):
            suffix = "" if index == 0 else f"-{index + 1}"
            exits = ("",) if index == 7 else (f"-in_err-found{suffix}", f"-in-Some{suffix}")
            for exit_name in exits:
                key = f"closed_pattern_raw-returns{exit_name}-clause-model known ="
                body = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual(re.findall(r"known\.parse_(\w+)_pattern(?:-found)?\.ensures", body),
                                 list(names[:index + 1]))

    def test_class_patterns_distinguish_the_separator_from_the_trailing_comma(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.class_patterns(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()

        def clause(name, suffix=""):
            key = f"{name}-returns{suffix}-clause-model known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        rules = ("class_without_arguments", "class_positional", "class_keywords", "class_positional_keywords")
        for index, name in enumerate(rules):
            term = clause(name)
            self.assertIn("known.class_head-found.ensures.edge", term)
            self.assertIn("known.class_node.ensures.model", term)
            self.assertEqual("known.optional-end.ensures.model" in term, index != 0)
            self.assertEqual("known.parse_positional_patterns-found.ensures.gather level" in term, index in (1, 3))
            self.assertEqual("known.parse_keyword_patterns-found.ensures.model level" in term, index >= 2)
        self.assertNotIn("parse_keyword_patterns", clause(rules[-1], "-then-not-at"))
        self.assertIn("parse_keyword_patterns", clause(rules[-1], "-then-not-at-2"))
        self.assertNotIn("known.class_node", clause(rules[-1], "-in_err-found-3"))
        final = clause("parse_class_pattern")
        self.assertEqual(final.count(".ensures.model level"), 3)
        order = [final.index(f"known.{rule}") for rule in rules]
        self.assertEqual(order, sorted(order))

    def test_class_node_keeps_the_arena_at_each_of_three_fallible_writes(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_class(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        writes = ("add_list-patterns", "push_identifiers-kwd_attrs", "add_list-kwd_patterns")
        for index, suffix in enumerate(("-in_err-patterns", "-in_err-kwd_attrs", "-in_err-kwd_patterns", "")):
            key = f"class_node-returns{suffix}-clause-model known ="
            term = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.finish.ensures.model" in term, index == 3)
            self.assertEqual("known.keyword_ranges-names.ensures.model" in term, index >= 1)
            for position, field in enumerate(writes):
                self.assertEqual(f"known.{field}.ensures.model" in term, position <= index)
            if suffix:
                self.assertIn(f"Err known.{suffix[1:]}.field-0", term)
                self.assertIn("known.end-state", term)

    def test_keyword_ranges_follow_every_optional_key_and_the_parser_state(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.keyword_ranges(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        self.assertIn("keywordranges.Ranges state.now keys.now result", linked)
        loop = invariant.read_text().split("parser-pattern-keyword_ranges = record {", 1)[1].split("\n}", 1)[0]
        self.assertIn("TrackRanges now.args.state.now now.args.keys.now now.ranges now.index", loop)
        proof = self.lib.read_text().split("keyword_ranges-loop-index-preserved known =", 1)[1]
        self.assertIn("known.element-keys.is", proof)
        present, absent = proof.split("| inr way", 1)
        self.assertIn("way.node_text_range.ensures.model", present)
        self.assertIn("way.push.ensures.value", present)
        self.assertIn("way.ranges-is", absent)
        self.assertNotIn("way.push", absent)

    def test_mapping_choice_retries_after_misses_and_commits_empty_braces(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.mapping_choice(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()

        def clause(suffix):
            key = f"parse_mapping_pattern-returns{suffix}-clause-model known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        for suffix in ("-in_err-budget", "-then-not-at", "-then-at"):
            self.assertNotIn("mapping_rest_only", clause(suffix))
            self.assertEqual("known.mapping_node.ensures.model" in clause(suffix), suffix == "-then-at")
        for suffix in ("-in_err-found", "-in-Some", "-in_err-found-2", "-in-Some-2", ""):
            term = clause(suffix)
            self.assertIn("known.mapping_rest_only-found.ensures.model", term)
            self.assertEqual("known.mapping_items_rest-found.ensures.model level" in term, suffix.endswith("-2") or not suffix)
            self.assertEqual("known.mapping_items_only.ensures.model level" in term, not suffix)

    def test_mapping_rest_records_the_capture_before_the_trailing_comma(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_rest(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        for rule, suffix in (("mapping_rest_only", ""), ("mapping_items_rest", "-2")):
            def clause(path):
                key = f"{rule}-returns{path}-clause-model known ="
                return proof.split(key, 1)[1].split("\n\n", 1)[0]

            if suffix:
                self.assertNotIn("parse_double_star_pattern", clause("-then-not-at"))
                self.assertIn("known.parse_items_pattern-found.ensures.model level", clause(""))
            for path in ("-in_err-found", "-else-found", "-then-not-at", ""):
                term = clause(path + suffix if path else "")
                self.assertIn("known.parse_double_star_pattern-found.ensures.model", term)
                self.assertEqual("known.optional-end.ensures.model" in term, path in ("-then-not-at", ""))
                self.assertEqual("known.node_range-name.ensures.model" in term, not path)
                self.assertEqual("known.mapping_node.ensures.model" in term, not path)
                self.assertEqual("known.empty_pairs.ensures.model" in term, not path and not suffix)

    def test_mapping_items_only_uses_the_optional_comma_before_the_brace(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_end(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        for suffix in ("-in_err-found", "-else-found", "-then-not-at", ""):
            key = f"mapping_items_only-returns{suffix}-clause-model known ="
            term = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.requires", term)
            self.assertIn("known.parse_items_pattern-found.ensures.model level", term)
            self.assertEqual("known.optional-end.ensures.model" in term, suffix in ("-then-not-at", ""))
            self.assertEqual("known.mapping_node.ensures.model" in term, not suffix)

    def test_mapping_node_filters_keys_before_writing_either_list(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_mapping(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        for suffix in ("-in_err-keys", "-in_err-patterns", ""):
            key = f"mapping_node-returns{suffix}-clause-model known ="
            term = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertLess(term.index("present_nodes-keys.ensures.model"), term.index("add_list-keys.ensures.model"))
            self.assertEqual("add_list-patterns.ensures.model" in term, suffix != "-in_err-keys")
            self.assertEqual("known.finish.ensures.model" in term, not suffix)

    def test_pair_gather_seeds_both_lists_and_keeps_the_chosen_pair_rule(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_gather(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()

        def clause(rule, suffix):
            key = f"{rule}-returns{suffix}-clause-model known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        for suffix in ("-in_err-found", "-else-found", "-in_err-sequence", ""):
            term = clause("gather_pairs", suffix)
            self.assertIn("known.parse_pair_item-found.ensures.model level k tag", term)
            for op in ("singleton_optional", "singleton_seq", "repeat_pair_item-sequence"):
                self.assertEqual(f"known.{op}.ensures.model" in term, suffix in ("-in_err-sequence", ""))
            self.assertEqual("known.matched.ensures.value" in term, not suffix)
        for rule, tag in (("parse_items_pattern", "key_value"), ("parse_keyword_patterns", "Keyword")):
            self.assertNotIn("known.gather_pairs", clause(rule, "-in_err-budget"))
            self.assertIn(f"known.gather_pairs.ensures.model level model.PairItem-{tag}-con refl", clause(rule, ""))

    def test_pair_loop_appends_both_columns_only_on_progress(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.lib.with_name("Invariants.antt")
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.pattern_loop(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        self.assertIn("now.args.which now.args.sequence now.state.old now.sequence", inv.read_text())
        self.assertIn("((level : ℕ) → TrackPatterns (patternentry.layer level)", inv.read_text())
        proof = self.lib.read_text()
        for suffix, op in (("loop-state-init", "begin_pattern_pairs"), ("loop-state-preserved", "keep_pattern_pair"),
                           ("returns-then-not-at-clause-model", "end_pattern_pairs"),
                           ("returns-in_err-found-clause-model", "end_pattern_pairs"),
                           ("returns-clause-model", "end_pattern_pairs")):
            key = f"parser-pattern-repeat_pair_item-{suffix} known = "
            body = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn(f"{op} (patternentry.layer level) known.args.source.now known.args.state.old known.args.budget known.args.which", body)
            child = op != "begin_pattern_pairs" and "not-at" not in suffix
            self.assertEqual("known.parse_pair_item-found.ensures.model level" in body, child)
            for column in ("keys", "values"):
                self.assertEqual(f"sequence-{column}-facts" in body, op == "keep_pattern_pair")
            self.assertEqual("known.after-match-found-2.branch" in body, suffix == "returns-clause-model")

    def test_pattern_pairs_allocate_keyword_names_only_after_the_value(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_pairs(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()

        def clause(rule, suffix=""):
            key = f"{rule}-returns{suffix}-clause-model known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        self.assertIn("known.parse_literal_expr-found.ensures.literal", clause("key_literal_or_attr"))
        self.assertIn("known.parse_attr.ensures.model", clause("key_literal_or_attr"))
        for rule in ("parse_key_value_pattern", "parse_keyword_pattern"):
            self.assertIn(f"way.{rule}.ensures.model level", clause("parse_pair_item"))
            self.assertNotIn("known.parse_pattern-found", clause(rule, "-then-not-at"))
            self.assertIn("known.parse_pattern-found.ensures.model level", clause(rule))
        for suffix in ("-in_err-found", "-else-found", "-in_err-name", ""):
            term = clause("parse_keyword_pattern", suffix)
            self.assertEqual("known.add_name-name.ensures.model" in term, suffix in ("-in_err-name", ""))

    def test_comprehensions_check_the_delimiter_before_storing_generators(self):
        path = "src/parser/expression.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.comprehension_displays(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", linked).split())
        proof = self.lib.read_text()
        for rule in ("genexp", "listcomp", "setcomp"):
            item = "genexp_element" if rule == "genexp" else "parse_named_expression"
            for i, suffix in enumerate(("-in_err-budget", "-then-not-at", "-in_err-found", "-else-found",
                                        "-in_err-found-2", "-else-found-2", "-then-not-at-2",
                                        "-in_err-generators", "")):
                key = f"parse_{rule}-returns{suffix}-clause-comprehension known ="
                term = proof.split(key, 1)[1].split("\n\n", 1)[0]
                self.assertEqual(f"known.{item}-found.ensures.named" in term, i >= 2)
                self.assertEqual("known.parse_for_if_clauses-found.ensures.model level" in term, i >= 4)
                self.assertEqual("known.add_list-generators.ensures.model" in term, i >= 7)
                self.assertEqual("known.finish.ensures.model" in term, not suffix)
        self.assertEqual(proof.count("known.parse_kvpair-found.ensures.model level"), 8)
        self.assertEqual(proof.count("known.in-Some-value.is"), 5)
        missing_key = proof.split("parse_dictcomp-returns-else-value-clause-comprehension known =", 1)[1].split("\n\n", 1)[0]
        self.assertIn("known.in-None-value.is", missing_key)
        self.assertNotIn("parse_for_if_clauses", missing_key)
        self.assertEqual(proof.count("known.add_list-generators.ensures.model"), 8)
        self.assertEqual(proof.count("known.finish.ensures.model"), 4)

    def test_comprehension_loop_tracks_the_chosen_target_level_and_requires_progress(self):
        path = "src/parser/comprehension.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        inv = self.lib.with_name("Invariants.antt")
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.comprehension_clause(self.root)
        native_model.comprehension_clauses(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/comprehension", original).split(),
                         port_runtime.erase("parser/comprehension", linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("known.loop-found.invariant.0, known.parse_for_if_clause-found.ensures.frame"), 3)
        self.assertIn("TrackClauseRun now.args.source.now now.args.state.old now.args.budget now.args.sequence",
                      inv.read_text())
        for suffix, op in (("loop-found-init", "begin"), ("loop-found-preserved", "keep"),
                           ("returns-in_err-found-clause-model", "end"), ("returns-clause-model", "end")):
            key = f"repeat_for_if_clause-{suffix} known ="
            term = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertIn(op + "_clauses", term)
            self.assertEqual("known.parse_for_if_clause-found.ensures.model" in term, op != "begin")
            self.assertEqual("known.if-end-end.is" in term, op == "keep")
        for suffix in ("-in_err-budget", "-in_err-sequence", "-then-end-pos", ""):
            key = f"parse_for_if_clauses-returns{suffix}-clause-model known ="
            term = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.repeat_for_if_clause-sequence.ensures.model level" in term, suffix != "-in_err-budget")

    def test_comprehensions_skip_the_async_prefix_and_attach_filters_to_the_current_clause(self):
        path = "src/parser/comprehension.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.comprehension_clause(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/comprehension", original).split(),
                         port_runtime.erase("parser/comprehension", linked).split())
        proof = self.lib.read_text()

        def clause(name, suffix):
            key = f"{name}-returns{suffix}-clause-model known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        for path in ("-in_err-budget", "-then-not-at", "-then-not-at-2", "-then-at", ""):
            term = clause("parse_for_if_clause", path)
            self.assertEqual("known.clause_after_for.ensures.model level" in term, path == "-then-at")
            self.assertEqual("known.clause_after_for-2.ensures.model level" in term, not path)
        for i, path in enumerate(("-in_err-found", "-else-found", "-then-not-at", "-in_err-found-2", "-else-found-2",
                                  "-in_err-conditions", "-in_err-ifs", "")):
            term = clause("clause_after_for", path)
            self.assertIn("known.if-is_async-eq1.branch", term)
            self.assertIn("known.parse_star_targets-found.ensures.targets level", term)
            self.assertEqual("known.parse_disjunction-found.ensures.logic" in term, i >= 3)
            self.assertEqual("known.repeat_if_condition-conditions.ensures.comma" in term, i >= 5)
            self.assertEqual("known.add_list-ifs.ensures.model" in term, i >= 6)
            self.assertEqual("known.finish.ensures.model" in term, not path)

    def test_case_block_consumes_the_guard_before_reading_the_body(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.case_block(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        stages = ("known.at_soft_keyword.ensures.model", "known.parse_patterns-found.ensures.model ready.0 ready.1",
                  "known.parse_guard-found.ensures.edge", "known.match-found-2.branch",
                  "known.parse_block-found.ensures.action level", "known.add_list-body_list.ensures.model",
                  "known.finish_solid.ensures.model")
        for suffix, count in (("-in_err-budget", 0), ("-then-not-at_soft_keyword", 1),
                              ("-in_err-found", 2), ("-else-found", 2), ("-in_err-found-2", 3),
                              ("-then-not-at", 4), ("-in_err-found-3", 5), ("-else-found-2", 5),
                              ("-in_err-body_list", 6), ("", 7)):
            key = f"parse_case_block-returns{suffix}-clause-action known ="
            term = proof.split(key, 1)[1].split("\n\n", 1)[0]
            self.assertEqual(tuple(stage for stage in stages if stage in term), stages[:count])

    def test_patterns_try_the_open_sequence_before_a_single_pattern(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_sequence(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()

        def clause(rule, suffix):
            key = f"{rule}-returns{suffix}-clause-model known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        for suffix in ("-in_err-found", "-else-found", "-in_err-patterns", ""):
            term = clause("patterns_sequence", suffix)
            self.assertIn("known.parse_open_sequence_pattern-found.ensures.gather level", term)
            self.assertEqual("known.add_list-patterns.ensures.model" in term, suffix in ("-in_err-patterns", ""))
            self.assertEqual("known.finish.ensures.model" in term, not suffix)
        for suffix in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
            term = clause("parse_patterns", suffix)
            self.assertEqual("known.patterns_sequence-found.ensures.model level" in term, suffix != "-in_err-budget")
            self.assertEqual("known.parse_pattern.ensures.model level" in term, not suffix)

    def test_as_pattern_wraps_the_actual_hit_and_retries_only_on_miss(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_as(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()

        def clause(rule, suffix):
            key = f"parse_{rule}-returns{suffix}-clause-model known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        for suffix in ("-in_err-found", "-else-found", "-then-not-at"):
            self.assertNotIn("parse_pattern_capture_target", clause("as_pattern", suffix))
        for suffix in ("-in_err-found-2", "-else-found-2", ""):
            term = clause("as_pattern", suffix)
            self.assertIn("known.parse_pattern_capture_target-found.ensures.model", term)
            self.assertEqual("known.node_range-name.ensures.model" in term, not suffix)
            self.assertEqual("known.finish.ensures.model" in term, not suffix)
        for rule, fallback in (("pattern", "or_pattern"), ("maybe_star_pattern", "pattern")):
            for suffix in ("-in_err-budget", "-in_err-found", "-in-Some", ""):
                self.assertEqual(f"known.parse_{fallback}.ensures.model level" in clause(rule, suffix), not suffix)

    def test_or_pattern_keeps_the_first_hit_unless_the_separator_loop_advances(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.pattern_or(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()

        def clause(suffix):
            key = f"parse_or_pattern-returns{suffix}-clause-model known ="
            return proof.split(key, 1)[1].split("\n\n", 1)[0]

        self.assertNotIn("parse_closed_pattern", clause("-in_err-budget"))
        self.assertNotIn("first_item", clause("-else-found"))
        self.assertIn("known.parse_closed_pattern-found.ensures.lookup", clause("-in_err-found"))
        self.assertIn("known.parse_closed_pattern-found.ensures.patterns) level", clause("-in_err-found"))
        for suffix in ("-in_err-sequence", "-then-end-end", "-in_err-patterns", ""):
            term = clause(suffix)
            self.assertIn("model.Separated-vbar_closed_pattern-con refl (closed_item level)", term)
            self.assertIn("known.repeat_separated-sequence.ensures.lines", term)
            self.assertEqual("known.add_list-patterns.ensures.model" in term, suffix in ("-in_err-patterns", ""))
            self.assertEqual("known.finish.ensures.model" in term, not suffix)

    def test_literal_choices_wrap_only_pattern_hits_before_the_singletons(self):
        path = "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(original)
        native_model.literal_choices(self.root)
        linked = (self.root / path).read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        proof = self.lib.read_text()
        for rule in ("pattern", "expr"):
            def clause(suffix):
                key = f"parse_literal_{rule}-returns{suffix}-clause-literal known ="
                return proof.split(key, 1)[1].split("\n\n", 1)[0]

            self.assertNotIn("signed_number_alone", clause("-in_err-budget"))
            for index, suffix in enumerate(("", "-2", "-3", "-4", "-5")):
                self.assertEqual("known.match_value" in clause("-in-Some" + suffix), rule == "pattern" and index < 3)
                self.assertNotIn("known.match_value", clause("-in_err-found" + suffix))
            last = clause("")
            self.assertIn("model.Singleton-False-con", last)
            self.assertEqual("known.parse_strings-found.ensures.strings" in last, rule == "pattern")
            self.assertEqual("known.literal_strings-found.ensures.gate" in last, rule == "expr")

    def test_complex_numbers_use_both_child_states_and_the_selected_operator(self):
        source = self.root / "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / "src/parser/pattern.rt").read_text()
        source.write_text(original)
        native_model.complex_numbers(self.root)
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", source.read_text()).split())
        proof = self.lib.read_text()
        real = ("-in_err-found", "-else-found")
        imag = ("-in_err-found-2", "-else-found-2", "")
        for suffix in (*real, "-then-not-at", *imag):
            clause = f"pattern-complex-returns{suffix}-clause-model known = pair_model"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.borrow-parse_signed_real_number.new", body)
            self.assertEqual("known.complex_token.ensures.value" in body, suffix not in real)
            self.assertEqual("known.borrow-parse_imaginary_number.new" in body, suffix in imag)
            self.assertEqual("known.complex_operator.ensures.value" in body, not suffix)
            self.assertEqual("known.finish.ensures.model" in body, not suffix)
        self.assertEqual(proof.count("known.complex-found.ensures.model"), 3)
        self.assertEqual(proof.count("known.complex.ensures.model"), 1)

    def test_name_actions_use_the_range_and_push_before_reporting_a_conversion(self):
        for module in ("action", "string"):
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.name_actions(self.root)
        proof = self.lib.read_text()
        for module in ("action", "string"):
            path = f"src/parser/{module}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(f"parser/{module}", original).split(),
                             port_runtime.erase(f"parser/{module}", linked).split())
        self.assertIn("known.node_range-range.ensures.model known.push.ensures.model", proof)
        self.assertIn("known.add_name.ensures.model", proof)
        for suffix in ("-in_err-descend", "-then-not-at", "-in_err-name", ""):
            self.assertIn(f"parse_fstring_conversion-returns{suffix}-clause-model known = conversion_model", proof)
        self.assertEqual(proof.count("known.add_name-name.ensures.model"), 2)

    def test_wildcard_checks_the_soft_word_before_finishing(self):
        source = self.root / "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / "src/parser/pattern.rt").read_text()
        source.write_text(original)
        native_model.wildcard(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        self.assertIn("wildcard.Exact source.now state.old state.new pos budget result", linked)
        proof = self.lib.read_text()
        for suffix in ("-in_err-descend", "-then-at", ""):
            self.assertIn(f"parse_wildcard_pattern-returns{suffix}-clause-model known = wildcard_model", proof)
        self.assertEqual(proof.count("known.at_soft_keyword.ensures.model"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)

    def test_capture_only_stores_a_name_after_both_guards_and_reuses_the_target_after_double_star(self):
        source = self.root / "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / "src/parser/pattern.rt").read_text()
        source.write_text(original)
        native_model.captures(self.root)
        linked = source.read_text()
        self.assertEqual(linked.count(" as capture };"), 1)
        self.assertIn("capture_rule.Checked source.now state.old state.new pos budget result", linked)
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", linked).split())
        for rule in ("Target", "Double"):
            self.assertIn(f"capture.{rule} source.now state.old state.new pos budget result", linked)
        proof = self.lib.read_text()
        for suffix in ("-in_err-descend", "-then-not-at", "-then-followed_by_pattern_stop", "-in_err-name", ""):
            self.assertIn(f"parse_pattern_capture_target-returns{suffix}-clause-model known = capture_target", proof)
        self.assertEqual(proof.count("known.store_name-name.ensures.model"), 2)
        for suffix in ("-in_err-budget", "-then-not-at", ""):
            self.assertIn(f"parse_double_star_pattern-returns{suffix}-clause-model known = double_star", proof)
        self.assertEqual(proof.count("known.parse_pattern_capture_target.ensures.model"), 1)

    def test_pattern_nodes_use_the_child_state_and_only_name_captures(self):
        source = self.root / "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / "src/parser/pattern.rt").read_text()
        source.write_text(original)
        native_model.pattern_nodes(self.root)
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", source.read_text()).split())
        proof = self.lib.read_text()
        for fn, first, child in (
            ("parse_capture_pattern", "-in_err-budget", "parse_pattern_capture_target"),
            ("star_capture", "-then-not-at", "parse_pattern_capture_target"),
            ("star_wildcard", "-then-not-at", "parse_wildcard_pattern"),
        ):
            for suffix in (first, "-in_err-found", "-else-found", ""):
                body = proof.split(f"{fn}-returns{suffix}-clause-model known = ", 1)[1].split("\n\n", 1)[0]
                self.assertEqual(f"known.borrow-{child}.new" in body, suffix != first)
                self.assertEqual(f"known.{child}-found.ensures.model" in body, suffix != first)
                self.assertEqual("known.finish.ensures.model" in body, not suffix)
                self.assertEqual("known.node_range-name.ensures.model" in body, not suffix and fn != "star_wildcard")

    def test_star_choice_uses_the_second_rule_only_after_a_miss(self):
        source = self.root / "src/parser/pattern.rt"
        original = (native_model.link.RATTLE / "src/parser/pattern.rt").read_text()
        source.write_text(original)
        native_model.star_pattern(self.root)
        self.assertEqual(port_runtime.erase("parser/pattern", original).split(),
                         port_runtime.erase("parser/pattern", source.read_text()).split())
        proof = self.lib.read_text()
        for suffix in ("-in_err-found", "-in-Some", ""):
            clause = f"star_pattern_raw-returns{suffix}-clause-model known = star_choice"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertIn("known.borrow-star_capture.new", body)
            self.assertIn("known.star_capture-found.ensures.model", body)
            self.assertEqual("known.star_wildcard.ensures.model" in body, not suffix)
        for suffix in ("-in_err-budget", ""):
            clause = f"parse_star_pattern-returns{suffix}-clause-model known = star_rule"
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual("known.in_ok-budget.field-0" in body, not suffix)
            self.assertEqual("known.star_pattern_raw.ensures.model" in body, not suffix)

    def test_constants_propagate_push_errors_and_only_construct_on_a_match(self):
        for module in ("action", "pattern"):
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.constants(self.root)
        proof = self.lib.read_text()
        for module in ("action", "pattern"):
            path = f"src/parser/{module}.rt"
            original = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(path, original).split(), port_runtime.erase(path, linked).split())
        for suffix in ("-in_err-node", ""):
            self.assertIn(f"parser-action-push_constant-returns{suffix}-clause-model known =", proof)
        self.assertEqual(proof.count("known.push-node.ensures.model"), 2)
        self.assertIn("known.node_range-range.ensures.model known.push_constant.ensures.model", proof)
        self.assertIn("constant_singleton-returns-then-not-at-clause-model known =", proof)
        self.assertEqual(proof.count("known.singleton_token.ensures.value"), 2)
        self.assertEqual(proof.count("known.add_constant.ensures.model"), 1)

    def test_links_byte_reads_and_lexer_predicates(self):
        files = {
            "ascii": ("byte_at", "is_digit", "is_line_end", "is_name_start", "is_name_continue"),
            "cursor": ("starts_gap",),
            "name": ("starts_name",),
            "number": ("is_hex_digit", "is_float_tail", "in_radix"),
            "string": ("is_quote",),
        }
        (self.root / "src/lexer").mkdir()
        (self.root / "specs").mkdir()
        root = native_model.link.RATTLE
        self.lib.write_text((root / "proofs/Lib.antt").read_text())
        (self.root / "specs/ByteTests.antt").write_text((root / "linked/ByteTests.antt").read_text())
        for file in files:
            path = f"src/lexer/{file}.rt"
            (self.root / path).write_text((root / path).read_text())
        native_model.byte_tests(self.root)
        proof = self.lib.read_text()
        for file, functions in files.items():
            path = f"src/lexer/{file}.rt"
            original = (root / path).read_text()
            linked = (self.root / path).read_text()
            self.assertEqual(linked.count("use Rattle.seedbed_python.specs.ByteTests as"), 1)
            self.assertEqual(linked.count("ensures model"), len(functions))
            for function in functions:
                self.assertIn(f"lexer-{file}-{function}-returns-clause-model-goal", proof)
            name = f"lexer/{file}"
            self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_enumerates_every_byte_for_structured_and_boolean_results(self):
        names = ("is_blank", "is_continuation", "is_letter", "is_brace", "is_hex_digit",
                 "prefix_radix", "prefix_letter", "literal", "interpolation")
        (self.root / "specs").mkdir()
        (self.root / "src/lexer").mkdir()
        sources = {}
        for file in ("lexer/cursor", "lexer/name", "lexer/number", "lexer/string", "parser/string", "check"):
            path = f"src/{file}.rt"
            sources[file] = (native_model.link.RATTLE / path).read_text()
            (self.root / path).write_text(sources[file])
        native_bytes.attach(self.root, native_model.paths)
        tables = (self.root / "specs/ByteResults.antt").read_text()
        self.assertIn("use ml.SeedbedPython.FunsPart023 as literals", tables)
        self.assertIn("literals.seedbed_python-lexer-string-format-raw", tables)
        self.assertIn("literals.bytes-raw", tables)
        self.assertIn("literals.template-raw", tables)
        dispatch = (self.root / "specs/DispatchTable.antt").read_text()
        self.assertIn("lex_token src s ≡", dispatch)
        self.assertIn("(Slice-index_usize ⦃cα = byte_code⦄ src s.pos) (route src s)", dispatch)
        token, operator = dispatch.split("pub operator_dispatch", 1)
        self.assertEqual(token.count("λ _. refl"), 256)
        self.assertEqual(operator.count("λ _. refl"), 256)
        self.assertIn("select src s _ refl", operator)
        lib = self.lib.read_text()
        for name in names:
            body = tables.split(f"table-{name} =\n")[1].split("\n\npub exact-")[0]
            self.assertEqual(body.count("refl, refl"), 256)
            self.assertIn(f"-{name}-returns-clause-model-goal", lib)
        for i in range(256):
            self.assertIn(f"encode literal (strings.literal {i})", tables)
        for file, source in sources.items():
            linked = (self.root / f"src/{file}.rt").read_text()
            self.assertEqual(port_runtime.erase(file, source).split(), port_runtime.erase(file, linked).split())

    def test_operator_table_covers_all_first_bytes_and_keeps_both_lookahead_bytes(self):
        source = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        source.write_text(original)
        (self.root / "specs").mkdir()
        native_bytes.operators(self.root, native_model.paths)
        self.assertEqual(port_runtime.erase("lexer", original).split(),
                         port_runtime.erase("lexer", source.read_text()).split())
        self.assertIn("symboltable.Operator first second third result", source.read_text())
        self.assertIn("operator_model known.args.first known.args.second known.args.third", self.lib.read_text())
        table = (self.root / "specs/SymbolTable.antt").read_text()
        rows = [line for line in table.splitlines() if "((λ _." in line]
        self.assertEqual(len(rows), 256)
        for n, row in enumerate(reversed(rows)):
            self.assertEqual("Option-none-con" in row, n not in b",;.+-*/<=>%&|^@~")
            if n in b"*/<>":
                self.assertIn(f"doubled b c (U8-of_nat {n} ", row)
            if n in b".+-*/<=>%&|^@":
                self.assertIn(f"symbol {n} (byte b) (byte c)", row)
        self.assertIn("model.TokenKind-eq_equal-con", table)
        self.assertIn("early.minus b", table)
        self.assertIn("early.with_equal b", table)
        self.assertIn("U8-of_nat 62 early.greater-proof_1", table)
        self.assertIn("impl.greater b c", table)
        self.assertIn("impl.seedbed_python-lexer-dot b c", table)

    def test_exclamation_checks_equals_before_context_and_reports_a_lone_mark(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.lex_exclamation(self.root)
        proof = self.lib.read_text()
        self.assertIn("exclamation.Checked source.now state.old state.new result", source.read_text())
        for path in ("-then-byte_at-eq61", "-then-context_levels-gt0", ""):
            self.assertIn(f"lex_exclamation-returns{path}-clause-model known = exclamation_model", proof)
        self.assertIn("known.emit-then-context_levels-gt0.ensures.model", proof)
        self.assertIn("known.end-state, refl", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_lex_text_checks_delimiters_in_order_before_scanning_a_middle_token(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.lex_text(self.root)
        self.assertIn("lextext.Lex source.now state.old state.new context result", source.read_text())
        proof = self.lib.read_text()
        for path in ("-then-closes", "-then-opens_field", "-then-closes_spec", "-in_err-end", "-then-end-pos", ""):
            self.assertIn(f"lex_text-returns{path}-clause-model known = lex_text_model", proof)
        for child, count in (("closes", 6), ("opens_field", 5), ("closes_spec", 4), ("middle_kind", 1)):
            self.assertEqual(proof.count(f"known.{child}.ensures.value"), count)
        self.assertEqual(proof.count("known.scan_text-end.ensures.model"), 3)
        for child in ("lex_string_end", "open_field", "close_field", "emit"):
            self.assertIn(f"known.{child}.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_text_loop_tracks_both_components_and_preserves_every_exit(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        invariant = self.lib.with_name("Invariants.antt")
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native = (native_model.link.RATTLE / "proofs/Lib.antt").read_text()
        self.lib.write_text(native)
        native_model.scan_text(self.root)
        self.assertIn("(now.args.start ≤ now.pos ×\n      WalkText now.source.now now.start now.context now.pos now.named)"
                      " ×\n      interpolated.Prefix", invariant.read_text())
        self.assertIn("textscan.Scan source.now start context result", source.read_text())
        proof = self.lib.read_text()
        for path in ("", "-then-text_stops", "-in_err-pos"):
            self.assertIn(f"scan_text-returns{path}-clause-model known = end_text", proof)
        for suffix in ("init", "preserved"):
            self.check_string_loop(native, proof, f"scan_text-loop-pos-{suffix}")
        self.assertIn("known.loop-pos.named known.loop-pos.invariant.0.1", proof)
        self.assertIn("known.in_ok-pos.field-0 known.loop-pos.invariant.0.1", proof)
        self.assertEqual(proof.count("known.skip_text_character-pos.ensures.model"), 2)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_text_characters_link_all_paths_and_clear_the_named_flag_at_braces(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.text_characters(self.root)
        self.assertIn("textcharacter.Skip source.now pos context named result", source.read_text())
        proof = self.lib.read_text()
        for path in ("-then-named", "-then-byte-eq125", "-in_err-end", "-then-byte-eq92",
                     "-then-not-triple", "-in_err-end-2", ""):
            self.assertIn(f"skip_text_character-returns{path}-clause-model known = text_character_model", proof)
        for child in ("line_end_error", "skip_escape", "skip_doubled_brace-end", "character_end-end"):
            self.assertIn(f"known.{child}.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_text_escape_propagates_offset_flag_and_character_errors(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.skip_escape(self.root)
        self.assertIn("textescape.Escape source.now pos context named result", source.read_text())
        proof = self.lib.read_text()
        for path in ("-then-next-len", "-then-escaped-eq125", "-then-byte_at-eq123", "-in_err-end", ""):
            self.assertIn(f"skip_escape-returns{path}-clause-model known = escape_model", proof)
        self.assertEqual(proof.count("known.character_end-end.ensures.model"), 2)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_string_end_emits_before_dropping_the_text_context(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.lex_string_end(self.root)
        self.assertIn("quoteend.End state.old state.new context result", source.read_text())
        proof = self.lib.read_text()
        self.assertIn("lex_string_end-returns-clause-model known = quote_end_model", proof)
        for witness in ("hit.borrow-emit.new", "hit.emit.ensures.model", "hit.end_kind.ensures.value",
                        "hit.drop_context.ensures.value", "miss.end-state", "miss.value-is"):
            self.assertIn(witness, proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_text_stops_tracks_named_escapes_and_arbitrary_contexts(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.text_stops(self.root)
        self.assertIn("textstops.Stops source.now pos context named result", source.read_text())
        proof = self.lib.read_text()
        self.assertIn("text_stops-returns-clause-model known = text_stops_model", proof)
        self.assertIn("known.args.source.now known.args.pos known.args.context known.args.named", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_quoted_dispatch_preserves_error_and_token_states(self):
        lexer = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        lexer.write_text(original)
        native_model.lex_quoted(self.root)
        self.assertIn("quoted.Lex source.now state.old state.new quote_at prefix result", lexer.read_text())
        proof = self.lib.read_text()
        for suffix in ("", "-else-interpolation", "-in_err-end"):
            self.assertIn(f"lex_quoted-returns{suffix}-clause-model known = quoted_model", proof)
        self.assertEqual(proof.count("known.interpolation-kind.ensures.model"), 3)
        self.assertEqual(proof.count("known.lex_string-end.ensures.model"), 2)
        self.assertIn("known.lex_string_start.ensures.model", proof)
        self.assertIn("known.in_err-end.is, (known.end-state, refl)", proof)
        self.assertIn("known.emit.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer", original).split(), port_runtime.erase("lexer", lexer.read_text()).split())

    def test_interpolated_opening_preserves_the_saved_context_and_emit(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.lex_string_start(self.root)
        self.assertIn("quotestart.Start source.now state.old state.new quote_at interpolation raw result",
                      source.read_text())
        proof = self.lib.read_text()
        for suffix in ("", "-then-context_levels-ge149"):
            self.assertIn(f"lex_string_start-returns{suffix}-clause-model known = quote_start_model", proof)
        for witness in ("save_context.ensures.model", "start_kind.ensures.value", "emit.ensures.model"):
            self.assertIn(f"known.{witness}", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_literal_dispatch_preserves_prefix_errors_and_both_widths(self):
        source = self.root / "src/lexer/string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/string.rt").read_text()
        source.write_text(original)
        native_model.lex_string(self.root)
        self.assertIn("stringread.Lex source.now start quote_at prefix result", source.read_text())
        proof = self.lib.read_text()
        for suffix in ("", "-else-literal"):
            self.assertIn(f"lex_string-returns{suffix}-clause-model known = lex_string_model", proof)
        self.assertEqual(proof.count("known.literal-kind.ensures.model"), 2)
        for width in ("single", "triple"):
            self.assertIn(f"{width}.scan_{width}.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/string", original).split(),
                         port_runtime.erase("lexer/string", source.read_text()).split())

    def check_string_loop(self, native, proof, goal):
        header = f"{goal} known ="
        self.assertEqual(proof.count(header), 1)
        tail = native.split(header + "\n    (grind default_tactic,", 1)[1].split("\npub ", 1)[0].rstrip()
        body = proof.split(header, 1)[1].split("\npub ", 1)[0].rstrip()
        self.assertTrue(body.startswith("\n    ((grind default_tactic, "))
        self.assertTrue(body.endswith(")," + tail))

    def test_quoted_string_loops_track_reads_and_all_returns(self):
        source = self.root / "src/lexer/string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/string.rt").read_text()
        source.write_text(original)
        invariant = self.lib.with_name("Invariants.antt")
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native = (native_model.link.RATTLE / "proofs/Lib.antt").read_text()
        self.lib.write_text(native)
        native_model.scan_single(self.root)
        native_model.scan_triple(self.root)
        self.assertIn("singlequote.Single source.now quote_at kind result", source.read_text())
        self.assertIn("triplequote.Triple source.now quote_at kind result", source.read_text())
        self.assertIn("WalkSingle now.source.now now.quote_at now.kind now.quote now.pos) ×\n      body.Prefix",
                      invariant.read_text())
        self.assertIn("WalkTriple now.source.now now.quote_at now.kind now.quote now.pos now.window) ×\n      body.Prefix",
                      invariant.read_text())
        proof = self.lib.read_text()
        for suffix in ("", "-then-byte-quote", "-then-is_line_end", "-in_err-pos"):
            self.assertIn(f"scan_single-returns{suffix}-clause-model known = end_single", proof)
        for suffix in ("", "-then-byte_at-quote", "-in_err-pos"):
            self.assertIn(f"scan_triple-returns{suffix}-clause-model known = end_triple", proof)
        for suffix in ("init", "preserved"):
            self.check_string_loop(native, proof, f"scan_single-loop-pos-{suffix}")
            self.check_string_loop(native, proof, f"scan_triple-loop-pos-{suffix}")
        self.check_string_loop(native, proof, "scan_triple-loop-pos-preserved-2")
        self.assertIn("known.loop-pos.invariant.0.1", proof)
        jump = proof.split("scan_triple-loop-pos-preserved known =", 1)[1].split("\n\n", 1)[0]
        self.assertIn("jump_triple", jump)
        self.assertIn("settled known.args.source.now known.loop-pos.pos known.element-source.value "
                      "known.loop-pos.window _ true", jump)
        step = proof.split("scan_triple-loop-pos-preserved-2 known =", 1)[1].split("\n\n", 1)[0]
        self.assertIn("more_triple", step)
        self.assertIn("known.loop-pos.window _ false", step)
        self.assertEqual(proof.count("known.skip_character-pos.ensures.model"), 4)
        self.assertEqual(port_runtime.erase("lexer/string", original).split(),
                         port_runtime.erase("lexer/string", source.read_text()).split())

    def test_blocks_of_sixteen_bytes_link_the_walk_and_the_short_window(self):
        source = self.root / "src/lexer/string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/string.rt").read_text()
        source.write_text(original)
        invariant = self.lib.with_name("Invariants.antt")
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native = (native_model.link.RATTLE / "proofs/Lib.antt").read_text()
        self.lib.write_text(native)
        native_model.plain_block(self.root)
        native_model.triple_block(self.root)
        self.assertIn("plainblock.Plain source.now pos quote result", source.read_text())
        self.assertIn("tripleblock.Blocked source.now pos quote window result", source.read_text())
        self.assertIn("(now.i ≤ 16 × PlainWalk now.source.now now.args.pos now.args.quote now.plain now.i) ×"
                      "\n      body.Plain", invariant.read_text())
        proof = self.lib.read_text()
        self.assertIn("plain_block-returns-clause-model known = end_plain", proof)
        self.assertIn("known.loop-i.invariant.0.1", proof)
        for suffix, lemma in (("init", "begin_plain"), ("preserved", "more_plain")):
            self.check_string_loop(native, proof, f"plain_block-loop-i-{suffix}")
            body = proof.split(f"plain_block-loop-i-{suffix} known =", 1)[1].split("\n\n", 1)[0]
            self.assertIn(lemma, body)
        short = proof.split("triple_block-returns-then-sub-lt16-clause-model known =", 1)[1].split("\n\n", 1)[0]
        full = proof.split("triple_block-returns-clause-model known =", 1)[1].split("\n\n", 1)[0]
        self.assertNotIn("known.plain_block.ensures.model", short)
        self.assertIn("known.plain_block.ensures.model", full)
        self.assertEqual(port_runtime.erase("lexer/string", original).split(),
                         port_runtime.erase("lexer/string", source.read_text()).split())

    def test_string_character_and_escape_paths_keep_kind_and_opening_offset(self):
        source = self.root / "src/lexer/string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/string.rt").read_text()
        source.write_text(original)
        native_model.string_characters(self.root)
        self.assertIn("stringcharacter.End source.now pos kind result", source.read_text())
        self.assertIn("stringcharacter.Skip source.now pos quote_at kind result", source.read_text())
        proof = self.lib.read_text()
        for suffix in ("", "-then-byte_at-eq10", "-then-byte-lt128"):
            self.assertIn(f"character_end-returns{suffix}-clause-model known = character_model", proof)
        for suffix in ("", "-then-source-ne92", "-then-next-len"):
            self.assertIn(f"skip_character-returns{suffix}-clause-model known = skip_character_model", proof)
        for number in ("", "-2"):
            self.assertIn(f"known.character_end{number}.ensures.model.0", proof)
        self.assertEqual(port_runtime.erase("lexer/string", original).split(),
                         port_runtime.erase("lexer/string", source.read_text()).split())

    def test_only_a_brace_can_end_a_replacement_field(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.closing(self.root)
        self.assertIn("fieldclose.Bracket state.old state.new kind closing result", source.read_text())
        self.assertIn("fieldclose.Brace state.old state.new result", source.read_text())
        proof = self.lib.read_text().split("known = bracket_model", 1)[1]
        bracket, brace = proof.split("known = brace_model", 1)
        for case in (bracket, brace):
            self.assertIn("known.field_context.ensures.model", case)
            self.assertIn("plain.close.ensures.model", case)
        self.assertIn("active.end-state, active.value-is", bracket)
        self.assertIn("active.close_field.ensures.model", brace)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_nested_fields_propagate_bracket_errors_before_changing_context(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.field_changes(self.root)
        proof = self.lib.read_text()
        for name, operation, limit in (("open", "Enter", "ge3"), ("close", "Leave", "le1")):
            self.assertIn(f"fieldchange.{operation} state.old state.new context result", source.read_text())
            for suffix in ("", f"-in_err-{name}", f"-then-fields-{limit}"):
                self.assertIn(f"{name}_field-returns{suffix}-clause-model known", proof)
            self.assertIn(f"known.{name}.ensures.model", proof)
        for number in ("", "-2"):
            self.assertIn(f"known.with_part{number}.ensures.model", proof)
            self.assertIn(f"known.replace_top{number}.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_bracket_stack_tracks_expected_closers_and_both_failures(self):
        source = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        source.write_text(original)
        native_model.brackets(self.root)
        linked = source.read_text()
        self.assertIn("bracketmatch.Match state.now closing result", linked)
        for operation in ("Open", "Close"):
            self.assertIn(f"brackets.{operation} state.old state.new kind closing result", linked)
        proof = self.lib.read_text()
        for name, early in (("open", "depth-ge200"), ("close", "not-closes_last_open"),
                            ("closes_last_open", "depth-len")):
            for suffix in ("", f"-then-{early}"):
                self.assertIn(f"lexer-{name}-returns{suffix}-clause-model known", proof)
        self.assertIn("known.closes_last_open.result known.closes_last_open.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer", original).split(), port_runtime.erase("lexer", linked).split())

    def test_colon_compares_ordinary_lookahead_and_the_format_spec_transition(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.lex_colon(self.root)
        self.assertIn("colon.Checked source.now state.old state.new", source.read_text())
        proof = self.lib.read_text()
        for path in ("-else-field_context", ""):
            self.assertIn(f"lex_colon-returns{path}-clause-model known = colon_model", proof)
        for call in ("field_context-context", "byte_at", "emit", "emit-2", "with_part", "replace_top"):
            self.assertIn(f"known.{call}.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", source.read_text()).split())

    def test_lex_operator_connects_all_delimiters_and_ordinary_lookahead(self):
        source = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        source.write_text(original)
        native_model.lex_operator(self.root)
        self.assertEqual(port_runtime.erase("lexer", original).split(),
                         port_runtime.erase("lexer", source.read_text()).split())
        self.assertIn("operatorscan.Checked source.now state.old state.new result", source.read_text())
        proof = self.lib.read_text().split("known = operator_scan", 1)[1]
        self.assertIn("operator_dispatch, (elim known.match-source.branch", proof)
        self.assertNotIn("absurd", proof)
        for name in ("open", "open-in_91", "open-in_123", "lex_closing_bracket",
                     "lex_closing_bracket-in_93", "lex_closing_brace"):
            self.assertIn(f"way.{name}.ensures.model", proof)
        self.assertIn("way.lex_colon.ensures.model", proof)
        self.assertIn("way.lex_exclamation.ensures.model", proof)
        for n in b"([{)]}:!":
            self.assertIn(f"way.in_{n}.is", proof)
        for name in ("byte_at-second", "byte_at-third", "operator"):
            self.assertIn(f"way.{name}.ensures.model", proof)
        self.assertIn("yes_hit.emit.ensures.model", proof)
        self.assertIn("way.operator.ensures.size", proof)
        self.assertIn("inr absent ↦ (None,", proof)

    def test_unicode_byte_proofs_keep_both_inputs_and_payload_bound(self):
        (self.root / "src/lexer").mkdir()
        for file in ("name", "encoding"):
            path = f"src/lexer/{file}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.utf8_bytes(self.root)
        proof = self.lib.read_text()
        self.assertIn("(lexer-name-CONTINUATION_CLASS-value {𝓁}) known.from.result", proof)
        self.assertIn("known.element-value.is known.ranges.byte refl (grind only known.from.ensures.value)", proof)
        self.assertIn("payload_model known.args.byte _ known.requires", proof)
        self.assertIn("second_model known.args.first known.args.second _", proof)
        for file, clauses in (("name", ("bytetests.Class byte", "utf8bytes.Second first second",
                                        "utf8bytes.Payload byte")),
                              ("encoding", ("utf8bytes.Bom source.now",))):
            path = f"src/lexer/{file}.rt"
            source = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            for clause in clauses:
                self.assertIn(f"ensures model {{ {clause} result }}", linked)
            self.assertEqual(port_runtime.erase(file, source).split(), port_runtime.erase(file, linked).split())

    def test_lex_name_links_the_initial_error_and_successful_suffix_scan(self):
        source = self.root / "src/lexer/name.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/name.rt").read_text()
        source.write_text(original)
        native_model.lex_name(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/name", original).split(), port_runtime.erase("lexer/name", linked).split())
        self.assertIn("ensures model { lexname.Lex source.now start result }", linked)
        self.assertIn("ensures error", linked)
        self.assertIn("ensures progress", linked)
        proofs = self.lib.read_text()
        for suffix in ("-then-width-eq0", ""):
            self.assertIn(f"lexer-name-lex_name-returns{suffix}-clause-model known = lex_name_model", proofs)
        self.assertEqual(proofs.count("known.start_width-width.ensures.model"), 2)
        self.assertIn("known.scan_name.ensures.model", proofs)

    def test_prefix_scan_keeps_the_native_mask_and_compares_both_results(self):
        source = self.root / "src/lexer/string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/string.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        for path in (invariant, self.lib):
            path.write_text((native_model.link.RATTLE / path.relative_to(self.root)).read_text())
        native_model.scan_prefix(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/string", original).split(), port_runtime.erase("lexer/string", linked).split())
        self.assertIn("ensures model { prefixscan.Scan source.now start result }", linked)
        self.assertIn("StringPrefix now.source.now now.args.start now.pos now.seen ×", invariant.read_text())
        self.assertIn("TrackPrefix now.source.now now.args.start now.pos now.seen", invariant.read_text())
        proofs = self.lib.read_text()
        for suffix in ("-then-seen-ne0", ""):
            self.assertIn(f"lexer-string-scan_prefix-returns{suffix}-clause-model known = prefix_end", proofs)
        self.assertIn("prefix_begin known.args.source.now known.args.start", proofs)
        self.assertIn("prefix_more known.args.source.now known.args.start", proofs)
        self.assertEqual(proofs.count("known.prefix_letter-letter.ensures.model"), 2)

    def test_scan_name_links_both_advances_and_all_three_exits(self):
        source = self.root / "src/lexer/name.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/name.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        loops = self.root / "proofs/Identifier.antt"
        loops.write_text((native_model.link.RATTLE / "proofs/Identifier.antt").read_text())
        native_model.scan_name(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/name", original).split(), port_runtime.erase("lexer/name", linked).split())
        self.assertIn("ensures model { scanname.Scan source.now start result }", linked)
        self.assertIn("ensures exact { identifier.Tail source.now start result }", linked)
        self.assertIn("NamePrefix now.source.now now.args.start now.pos ×", invariant.read_text())
        self.assertIn("TrackName now.source.now now.args.start now.pos", invariant.read_text())
        proofs = self.lib.read_text() + loops.read_text()
        self.assertEqual(proofs.count("known.loop-pos.invariant.3"), 5)
        self.assertEqual(proofs.count("known.loop-pos.invariant.2"), 5)
        self.assertEqual(proofs.count("ident.more"), 2)
        for suffix in ("-then-class-eq0", "-then-width-eq0", ""):
            self.assertIn(f"lexer-name-scan_name-returns{suffix}-clause-model known = scan_stop", proofs)
        self.assertIn("scan_begin known.args.source.now known.args.start", proofs)
        self.assertEqual(proofs.count("scan_more known.args.source.now known.args.start"), 2)
        self.assertEqual(proofs.count("known.continuation_class-class.ensures.model"), 4)
        self.assertEqual(proofs.count("known.continue_width-width.ensures.model"), 2)

    def test_conversion_letters_link_the_ascii_and_both_decoder_paths(self):
        source = self.root / "src/lexer/name.rt"
        source.parent.mkdir()
        (self.root / "specs").mkdir()
        original = (native_model.link.RATTLE / "src/lexer/name.rt").read_text()
        source.write_text(original)
        native_model.conversion_letter(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/name", original).split(), port_runtime.erase("lexer/name", linked).split())
        self.assertIn("ensures model { conversionscalar.Scalar code first result }", linked)
        self.assertIn("ensures model { conversionletter.Letter source.now start result }", linked)
        table = (self.root / "specs/ConversionKeys.antt").read_text()
        expected = {letter: [] for letter in "ars"}
        for n in range(128, 0x110000):
            c = chr(n)
            if c.isidentifier() and (letter := unicodedata.normalize("NFKC", c)) in expected:
                expected[letter].append(n)
        for label, letter in (("ascii", "a"), ("repr", "r"), ("str", "s")):
            keys = table.split(f"{label}_keys = ", 1)[1].splitlines()[0]
            self.assertEqual(list(map(int, re.findall(r"\d+", keys))), expected[letter])
        with self.assertRaisesRegex(ValueError, "conversion_scalar"):
            native_model.conversion_keys(original.replace("return b'a';", "return b'r';"))
        proofs = self.lib.read_text()
        for suffix in ("-then-matches", "-then-matches-2", "-then-matches-3", ""):
            self.assertEqual(1, proofs.count(f"conversion_scalar-returns{suffix}-clause-model known = scalar_model"))
        for letter in "ars":
            self.assertEqual(1, proofs.count(f"way.matches!in_{expected[letter][0]}.is"))
        for i, suffix in enumerate(("", "-code", "-code-2")):
            self.assertEqual(3 - i, proofs.count(f"way.matches!in_default{suffix}.is"))
        self.assertEqual(2, proofs.count("known.byte_at-first.ensures.model"))
        self.assertEqual(1, proofs.count("known.decode.ensures.model"))
        self.assertEqual(1, proofs.count("way.conversion_scalar.ensures.model"))
        self.assertIn("None, way.in-None.is, way.value-is", proofs)

    def test_constant_alias_tables_match_the_pinned_unicode_database(self):
        names = ("None", "True", "False")
        expected = {letter: [] for letter in set("".join(names))}
        for n in range(128, 0x110000):
            c = chr(n)
            if not ("x" + c).isidentifier():
                continue
            folded = unicodedata.normalize("NFKC", c)
            if folded in expected:
                expected[folded].append(n)
            elif len(folded) != 1:
                self.assertFalse(any(folded in name for name in names), (n, folded))
        root = native_model.link.RATTLE
        rust = root.parents[1] / "crates/seedbed_python/src/lexer/name.rs"
        for path in (rust, root / "src/lexer/name.rt"):
            source = path.read_text()
            keys = native_model.conversion_keys(source)
            classes = {}
            for label, letter in (("ascii", "a"), ("repr", "r"), ("str", "s")):
                row = keys.split(f"{label}_keys = ", 1)[1].splitlines()[0]
                classes[letter] = list(map(int, re.findall(r"\d+", row)))
            for row in keys.split("constants =\n", 1)[1].split("\n\n", 1)[0].splitlines()[:-1]:
                letter, *codes = map(int, re.findall(r"\d+", row))
                classes[chr(letter)] = codes
            self.assertEqual(classes, expected, path)
            with self.assertRaisesRegex(ValueError, "constant_scalar"):
                native_model.conversion_keys(source.replace("return b'N';", "return b'T';"))

    def test_future_tables_cover_every_nfkc_identifier_fragment(self):
        names = ("None", "True", "False", "__future__", *__future__.all_feature_names)
        expected = {}
        for n in range(128, 0x110000):
            c = chr(n)
            if ("x" + c).isidentifier():
                folded = unicodedata.normalize("NFKC", c)
                if any(folded in name for name in names):
                    expected[n] = folded
        self.assertEqual({value for value in expected.values() if len(value) > 1}, {"iv", "vi", "st"})
        root = native_model.link.RATTLE
        rust = root.parents[1] / "crates/seedbed_python/src/lexer/name.rs"
        for path in (rust, root / "src/lexer/name.rt"):
            source = path.read_text()
            keys = native_model.conversion_keys(source)
            actual = {}
            for label, letter in (("ascii", "a"), ("repr", "r"), ("str", "s")):
                row = keys.split(f"{label}_keys = ", 1)[1].splitlines()[0]
                for code in map(int, re.findall(r"\d+", row)):
                    self.assertNotIn(code, actual)
                    actual[code] = letter
            for table, width in (("constants", 1), ("features", 1), ("pairs", 2)):
                rows = keys.split(f"{table} =\n", 1)[1].split("\n\n", 1)[0].splitlines()[:-1]
                for row in rows:
                    values = list(map(int, re.findall(r"\d+", row)))
                    for code in values[width:]:
                        self.assertNotIn(code, actual)
                        actual[code] = "".join(map(chr, values[:width]))
            self.assertEqual(actual, expected, path)
            with self.assertRaisesRegex(ValueError, "future_pair"):
                native_model.conversion_keys(source.replace("width, b'v'", "width, b'i'"))

    def test_future_letters_link_pairs_the_scalar_fallback_and_utf8_decoder(self):
        source = self.root / "src/lexer/name.rt"
        source.parent.mkdir()
        (self.root / "specs").mkdir()
        original = (native_model.link.RATTLE / "src/lexer/name.rt").read_text()
        source.write_text(original)
        native_model.conversion_letter(self.root)
        native_model.constant_letter(self.root)
        native_model.future_letter(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/name", original).split(), port_runtime.erase("lexer/name", linked).split())
        self.assertIn("ensures model { conversionscalar.Future code first result }", linked)
        self.assertIn("ensures model { conversionscalar.FuturePair code first width result }", linked)
        self.assertIn("ensures model { conversionletter.FutureLetter source.now start result }", linked)
        proofs = self.lib.read_text()
        self.assertEqual(proofs.count("known = future_scalar_model "), len(native_model.FUTURE_LETTERS) + 1)
        self.assertEqual(proofs.count("known = future_pair_model "), 4)
        self.assertIn("known.constant_scalar.ensures.model", proofs)
        self.assertIn("known.future_scalar.ensures.model", proofs)
        self.assertEqual(proofs.count("known = future_letter_model "), 2)
        self.assertIn("way.future_pair.ensures.model", proofs)

    def test_constant_words_link_guards_each_letter_and_the_three_spellings(self):
        source = self.root / "src/lexer/name.rt"
        source.parent.mkdir()
        self.lib.write_text((native_model.link.RATTLE / "proofs/Lib.antt").read_text())
        original = (native_model.link.RATTLE / "src/lexer/name.rt").read_text()
        source.write_text(original)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_model.constant_letter(self.root)
        native_model.native_constant.word(self.root, native_model.paths)
        native_model.native_constant.names(self.root, native_model.paths)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/name", original).split(), port_runtime.erase("lexer/name", linked).split())
        self.assertIn("ensures model { conversionscalar.Constant code first result }", linked)
        self.assertIn("ensures model { constantword.Match source.now start end word.now result }", linked)
        self.assertIn("ensures model { constantname.Name source.now start end result }", linked)
        args = "now.source.now now.args.start now.args.end now.word.now now.index now.pos"
        self.assertIn(f"constant_match.Walk {args} ×\n      WalkWord {args};", invariant.read_text())
        proofs = self.lib.read_text()
        for role, step in (("init", "begin"), ("preserved", "more")):
            head = f"\nlexer-name-constant_word-loop-index-{role} known ="
            self.assertEqual(1, proofs.count(head))
            body = proofs.split(head, 1)[1].split("\n\n", 1)[0]
            native, model = body.split(f"word_{step} known.args.source.now")
            self.assertIn(f"constant_match.{step} known.args.source.now", native)
            if role == "preserved":
                self.assertIn("known.loop-index.invariant.1", native)
                self.assertIn("known.loop-index.invariant.2", model)
        for branch in ("-then-letter-sub", ""):
            for label, slot in (("exact", 1), ("model", 2)):
                head = f"\nlexer-name-constant_word-returns{branch}-clause-{label} known ="
                self.assertEqual(1, proofs.count(head))
                body = proofs.split(head, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"known.loop-index.invariant.{slot}", body)
        self.assertEqual(proofs.count("known = constant_scalar_model "), 9)
        self.assertIn("known.conversion_scalar.ensures.model", proofs)
        self.assertIn("way.constant_scalar.ensures.model", proofs)
        self.assertEqual(proofs.count("known = word_model "), 3)
        self.assertEqual(proofs.count("known.constant_letter-letter.ensures.model"), 2)
        body = proofs.split("constant_name-returns-clause-model known = constant_name_model ", 1)[1]
        self.assertIn("known.constant_word.ensures.model", body)
        self.assertIn("way.constant_word-else-constant_word.ensures.model", body)
        self.assertIn("way.constant_word-else-constant_word-2.ensures.model", body)

    def test_identifier_widths_compose_the_decoder_selector_and_range_proofs(self):
        source = self.root / "src/lexer/name.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/name.rt").read_text()
        source.write_text(original)
        native_model.name_widths(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/name", original).split(), port_runtime.erase("lexer/name", linked).split())
        proofs = self.lib.read_text()
        for role, name in (("start", "Initial"), ("continue", "Subsequent")):
            self.assertIn(f"ensures exact {{ identifier.{name} source.now pos result }}", linked)
            self.assertIn(f"ensures model {{ namewidth.{name} source.now pos result }}", linked)
            for suffix in ("-then-byte-lt128", "-else-decode", ""):
                goal = f"lexer-name-{role}_width-returns{suffix}-clause-model known = {name.lower()}_width"
                self.assertIn(goal, proofs)
            self.assertIn(f"known.is_name_{role}.ensures.model", proofs)
            self.assertIn(f"known.xid_{role}.ensures.model, known.in_ranges.ensures.model", proofs)
        self.assertEqual(proofs.count("known.decode-code.ensures.model"), 4)

    def test_xid_selectors_return_the_certified_slice_contents(self):
        source = self.root / "src/lexer/xid.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/xid.rt").read_text()
        source.write_text(original)
        native_model.xid_selection(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/xid", original).split(), port_runtime.erase("lexer/xid", linked).split())
        self.assertEqual(linked.count("as xidselection"), 1)
        for role in ("start", "continue"):
            self.assertIn(f"ensures selection {{ result.now ≡ xid.{role} code }}", linked)
            self.assertIn(f"ensures model {{ xidselection.{role.title()} code result.now }}", linked)
            clause = f"lexer-xid-xid_{role}-returns-clause-model known = xid_{role}_model known.args.code _"
            self.assertIn(clause, self.lib.read_text())

    def test_range_search_links_both_endpoints_and_the_exhausted_window(self):
        source = self.root / "src/lexer/name.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/name.rt").read_text()
        source.write_text(original)
        native_model.range_search(self.root)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("lexer/name", original).split(), port_runtime.erase("lexer/name", linked).split())
        self.assertIn("ensures membership { names.Sorted ranges.now", linked)
        self.assertIn("ensures model { rangesearch.Search ranges.now code result }", linked)
        for suffix in ("-else-code-range", ""):
            clause = f"lexer-name-in_ranges-returns{suffix}-clause-model known = search_model known.args.ranges.now known.args.code"
            self.assertIn(clause, self.lib.read_text())

    def test_multibyte_decoders_link_the_scalar_width_and_all_early_returns(self):
        (self.root / "src/lexer").mkdir()
        (self.root / "specs").mkdir()
        (self.root / "specs/Widths.antt").touch()
        path = "src/lexer/name.rt"
        source = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(source)
        self.lib.write_text("from RattleGenerated.Prelude use inl, inr\n"
                            "from Rattle.core.specs.Lemmas.Auto use with_elements\n" + self.lib.read_text())
        native_model.decode_widths(self.root)
        proof = self.lib.read_text()
        linked = (self.root / path).read_text()
        for width, name in enumerate(("Two", "Three", "Four"), 2):
            self.assertIn(f"widths.Decode{name} source.now pos first result", linked)
            self.assertIn(f"(Some (known.code.result, {width})) known.requires", proof)
            branches = ("is_continuation",) if width == 2 else ("second_in_range", "is_continuation")
            for test in branches + (("is_continuation-2",) if width == 4 else ()):
                self.assertIn(f"decode_{name.lower()}-returns-then-not-{test}-clause-model known =", proof)
        self.assertEqual(proof.count("None known.requires"), 6)
        self.assertIn("decode.Exact source.now pos result", linked)
        self.assertIn("decode_model known.args.source.now known.args.pos _ known.byte_at-first.result "
                      "known.byte_at-first.ensures.model (grind only known.after-if-first-ge194.branch)", proof)
        self.assertEqual(port_runtime.erase("lexer/name", source).split(), port_runtime.erase("lexer/name", linked).split())

    def test_text_validation_uses_the_first_window_error_unchanged(self):
        (self.root / "src/lexer").mkdir()
        (self.root / "specs").mkdir()
        (self.root / "specs/TextCheck.antt").touch()
        path = "src/lexer/encoding.rt"
        source = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(source)
        native_model.source_text(self.root)
        linked = (self.root / path).read_text()
        self.assertIn("ensures model { textcheck.Exact source.now result }", linked)
        proof = self.lib.read_text()
        self.assertIn("check_text_model known.args.source.now (Ok tt)", proof)
        self.assertIn("check_text_model known.args.source.now (Err known.in_err-pos.field-0)", proof)
        self.assertIn("(lexer-encoding-check_text-returns-in_err-pos known).1", proof)
        self.assertEqual(port_runtime.erase("lexer/encoding", source).split(),
                         port_runtime.erase("lexer/encoding", linked).split())

    def test_native_xid_keeps_the_statement_and_unfolding_list(self):
        examples = (
            ("Spec-continue_0-proof_1_1-proof_1_1", "El (Eqᵖ {0} Bool (Proofs-Lexical-fits 0 2790 xs) true)",
             "compare-Proofs-Lexical-fits 0 2790 xs"),
            ("Spec-start_1-proof_1_1-proof_1_2", "El (Eqᵖ {0} Bool (ordered 2947 xs) true)",
             "compare-ordered 2947 xs"),
            ("Spec-start-sub_continue-proof_1_1-proof_1_4-aux1",
             "◌≡◌ {0} {A = Bool} (Bool-beq (XidCertificate-covered (append xs ys) zs) true) true",
             "compare-XidCertificate-covered (append xs ys) zs"),
        )
        for name, goal, check in examples:
            tables = "xs ys zs" if name.endswith("-aux1") else "xs"
            header = f"pub {name} : {goal}\nunfolding {tables}\n{name} =\n"
            proof = native_xid.certificate(name, header + "  old")
            self.assertTrue(proof.startswith(header))
            self.assertIn(check, proof)
            with self.assertRaises(ValueError):
                native_xid.certificate(name, header.replace("true", "false") + "  old")
        with self.assertRaisesRegex(ValueError, "37 XID"):
            native_xid.accelerate(header + "  old", "")
        with self.assertRaisesRegex(ValueError, "15 XID"):
            native_xid.tables("")
        with self.assertRaisesRegex(ValueError, "unexpected comparison"):
            native_xid.parameterize("ordered", "abbrev pub ordered : (a : ℕ) → Bool\nordered a = true")

    def public_package(self):
        for path in ("src/lexer.rt", "src/parser.rt", "src/check.rt", "proofs/Invariants.antt", "proofs/Lib.antt"):
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_file.parse(self.root, native_model.paths)
        native_rules.public_rule(self.root, native_model.paths)
        native_check.whole_check(self.root, native_model.paths)
        native_check.whole_correct(self.root, native_model.paths)

    def test_final_package_rejects_an_omitted_tokenizer_link(self):
        self.public_package()
        with patch.object(native_model, "assemble"):
            with self.assertRaisesRegex(ValueError, "tokenize.startup_model"):
                native_model.prepare(None, None, self.root)
            native_model.token_startup(self.root)
            with self.assertRaisesRegex(ValueError, "tokenize_batched.startup_model"):
                native_model.prepare(None, None, self.root)
            native_batch.attach(self.root, native_model.paths)
            native_model.prepare(None, None, self.root)

    def test_batched_tokenizer_links_every_exit_and_loop_step(self):
        self.public_package()
        native_model.token_startup(self.root)
        native_batch.attach(self.root, native_model.paths)
        source = (self.root / "src/lexer.rt").read_text()
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        self.assertEqual(port_runtime.erase("lexer", original).split(), port_runtime.erase("lexer", source).split())
        self.assertIn("ensures model { batchlex.Batch source.now state.old state.new result }", source)
        proof = self.lib.read_text()
        invariants = (self.root / "proofs/Invariants.antt").read_text()
        self.assertIn("BatchInside now.source.now now.args.state.old now.state.old) ×\n"
                      "      (Stack now.args.state.old → Stack now.state.old)", invariants)
        self.assertIn("known.loop-state.invariant.0.2", proof)
        self.assertIn("ensures steps { tokenization.Run false source.now result }", source)
        self.assertIn("Active true now.source.now now.state ×\n      Active false now.source.now now.state", invariants)
        self.assertEqual(proof.count("known.batch_step.ensures.steps known.loop-state.invariant.2"), 2)
        for name, flag, mode in (("tokenize", "false", "single_step"), ("tokenize_batched", "true", "batched")):
            self.assertIn(f"Track now.source.now now.state) × Active {flag} now.source.now now.state", invariants)
            self.assertIn(f"ensures run {{ tokenization.Run {flag} source.now result }}", source)
            for ending, lemma in (("init", "start"), ("preserved", "next")):
                header = f"\nlexer-{name}-loop-state-{ending} known ="
                self.assertEqual(proof.count(header), 1)
                term = proof.split(header, 1)[1].split("\n\n", 1)[0]
                self.assertIn(f"walk.{lemma} {mode} ", term)
                self.assertIn("(enter_loop" if ending == "init" else "known.loop-state.invariant.0", term.split())
        for branch in ("-in_err-checked", "-in_err-state", "-in_err-batch_step", ""):
            clause = f"lexer-tokenize_batched-returns{branch}-clause-startup_model known = public_tokens "
            self.assertEqual(proof.count(clause), 1)
        for branch in ("-then-context_levels-ne0", "-in_err-lex_line_start", "-in_10", "-then-is_quote",
                       "-in_9", "-else-byte-eq58", "-in_err-open", "-in_err-open-2", "-in_err-open-3",
                       "-in_err-close", "-in_err-close-2", "-in_err-close-3", ""):
            self.assertEqual(proof.count(f"\nlexer-batch_step-returns{branch}-clause-model known ="), 1)
        self.assertIn("Active false now.source.now now.args.state.old → BatchCursor now.source.now now.state.old", invariants)
        for goal, linked, native in [
            ("init", "batch_begin", "line"),
            ("preserved", "batch_space", "space"),
            *((f"preserved-{index}", "batch_more", "onward") for index in range(2, 9)),
        ]:
            header = f"\nlexer-batch_step-loop-state-{goal} known ="
            self.assertEqual(proof.count(header), 1)
            term = proof.split(header, 1)[1].split("\n\n", 1)[0]
            self.assertEqual(term.count(f"batch_lex.{linked} "), 1)
            self.assertEqual(term.count(f"cursor.{native} "), 1)

    def test_owned_file_preserves_the_pattern_flag_and_raw_input(self):
        self.public_package()
        source = (self.root / "src/parser.rt").read_text()
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", source).split())
        self.assertIn("ensures whole { wholefile.Marks source.now tokens result }", source)
        proof = self.lib.read_text()
        for branch in ("-in_err-state", "-in_err-found", "-in_err-refusal", ""):
            goal = f"parser-parse_owned-returns{branch}-clause-"
            for label in ("action", "whole"):
                self.assertEqual(1, proof.count(f"\n{goal}{label} known ="))
        self.assertIn("known.start_owned-state.ensures.model", proof)

    def test_public_contracts_reject_wrong_scope_and_weakened_statements(self):
        self.public_package()
        native_model.token_startup(self.root)
        native_batch.attach(self.root, native_model.paths)
        native_model.check_public_contracts(self.root)
        for (file, name), clauses in native_model.PUBLIC_CONTRACTS.items():
            path = self.root / f"src/{file}.rt"
            original = path.read_text()
            before, after = original.split(f"pub fn {name}(")
            for label, statement in clauses.items():
                with self.subTest(name=name, label=label):
                    module, predicate = statement.split(".", 1)
                    clause = f"    ensures {label} {{ {module.lower()}.{predicate} }}"
                    for replacement in ("", f"    ensures {label} {{ ⊤ }}",
                                        f"    requires {{ ⊥ }}\n{clause}"):
                        path.write_text(f"{before}pub fn {name}(" + after.replace(clause, replacement, 1)
                                        + "\n" + clause + "\n")
                        with self.assertRaisesRegex(ValueError, name):
                            native_model.check_public_contracts(self.root)
                    path.write_text(original)

    def test_tokenize_links_both_early_errors_and_the_initial_loop_state(self):
        lexer = self.root / "src/lexer.rt"
        source = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        lexer.write_text(source)
        invariant = self.root / "proofs/Invariants.antt"
        invariant.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        self.lib.write_text((native_model.link.RATTLE / "proofs/Lib.antt").read_text())
        native_model.token_startup(self.root)
        linked = lexer.read_text()
        self.assertIn("ensures startup_model { whole.Public source.now result }", linked)
        self.assertIn("now.state.levels ≤ length now.state.outer_indents × Track now.source.now now.state", invariant.read_text())
        proof = self.lib.read_text()
        for branch in ("-in_err-check_text", "-in_err-state", "-in_err-lex_step", ""):
            self.assertIn(f"lexer-tokenize-returns{branch}-clause-startup_model known =\n"
                          "    public_tokens known.args.source.now _ known.ranges.source-items\n"
                          "      (grind only (known.ranges.source-length, known.wide_words.address_space))", proof)
        self.assertIn("verified_tokens _ _ (text_failure known.args.source.now known.in_err-check_text.field-0", proof)
        self.assertIn("known.check_text.ensures.model (grind only known.in_err-check_text.is)", proof)
        self.assertIn("known.check_text.ensures.value.0, known.in_err-check_text.is, accepted.0", proof)
        self.assertIn("verified_tokens _ _ (start_failure known.args.source.now known.in_err-state.field-0", proof)
        self.assertIn("encoding_failure known.args.source.now known.in_err-state.field-0", proof)
        self.assertIn("enter_loop known.args.source.now known.in_ok-state.field-0", proof)
        self.assertIn("keep_entry known.args.source.now known.loop-state.state known.borrow-lex_step.new", proof)
        self.assertIn("known.lex_step.ensures.model, known.in_ok-lex_step.is", proof)
        self.assertIn("stopped known.args.source.now known.loop-state.state\n"
                      "      known.borrow-lex_step.new known.in_err-lex_step.field-0 known.loop-state.invariant.0", proof)
        self.assertIn("known.lex_step.ensures.model, known.in_err-lex_step.is", proof)
        self.assertIn("finished known.args.source.now known.loop-state.state _ known.loop-state.invariant.0\n"
                      "      known.finish.ensures.model (grind default_tactic)", proof)
        self.assertEqual(proof.count("known.check_text.ensures.model known.start_state-state.ensures.model"), 2)
        self.assertEqual(port_runtime.erase("lexer", source).split(), port_runtime.erase("lexer", linked).split())

    def test_declaration_scans_preserve_the_run_and_start(self):
        (self.root / "src/lexer").mkdir()
        path = "src/lexer/encoding.rt"
        source = (native_model.link.RATTLE / path).read_text()
        (self.root / path).write_text(source)
        native_model.declaration_runs(self.root)
        linked = (self.root / path).read_text()
        self.assertIn("ensures model { runs.Test byte run result }", linked)
        self.assertIn("ensures model { runs.Scan source.now start run result }", linked)
        self.assertIn("ensures model { marker.Test source.now pos result }", linked)
        self.assertEqual(linked.count("as runs"), 1)
        proof = self.lib.read_text()
        self.assertIn("in_run_model known.args.byte known.args.run _", proof)
        self.assertIn("scan_run_model known.args.source.now known.args.start known.args.run _", proof)
        for branch in ("-then-sub-lt7", ""):
            self.assertIn(f"lexer-encoding-at_coding-returns{branch}-clause-model known = "
                          "at_coding_model known.args.source.now known.args.pos _ known.requires", proof)
        self.assertIn("ensures model { first.Declared source.now start end result }", linked)
        for branch in ("-then-name_end-begin", "-then-source-ne35", ""):
            self.assertIn(f"lexer-encoding-declared_name-returns{branch}-clause-model known = "
                          "declared_model known.args.source.now known.args.start known.args.end _", proof)
        self.assertIn("ensures model { second.Blank source.now start result }", linked)
        self.assertIn("ensures model { second.Next source.now start first_end result }", linked)
        self.assertIn("blank_model known.args.source.now known.args.start _", proof)
        for branch in ("-then-first_end-len", ""):
            self.assertIn(f"lexer-encoding-second_line_name-returns{branch}-clause-model known = "
                          "second_line_model known.args.source.now known.args.start known.args.first_end _", proof)
        self.assertIn("ensures model { encodingnames.Check source.now start marked result }", linked)
        self.assertIn("declaration_model known.args.source.now known.args.start known.args.marked _ "
                      "known.match-declared_name.found", proof)
        self.assertIn("known.declared_name.ensures.selection, known.match-declared_name.branch", proof)
        self.assertEqual(port_runtime.erase("lexer/encoding", source).split(),
                         port_runtime.erase("lexer/encoding", linked).split())

    def test_lexer_start_compares_both_bom_paths_and_their_declaration_errors(self):
        lexer = self.root / "src/lexer.rt"
        source = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        lexer.write_text(source)
        native_model.lexer_start(self.root)
        linked = lexer.read_text()
        self.assertIn("ensures model { lexerstart.Start source.now result }", linked)
        proof = self.lib.read_text()
        for branch in ("-in_err-check_declaration", "-in_err-check_declaration-2", "-then-not-has_byte_order_mark", ""):
            self.assertIn(f"lexer-start_state-returns{branch}-clause-model known = "
                          "lexer_start_model known.args.source.now _", proof)
        self.assertEqual(port_runtime.erase("lexer", source).split(), port_runtime.erase("lexer", linked).split())

    def test_implicit_newline_compares_the_last_byte_after_the_bom(self):
        lexer = self.root / "src/lexer.rt"
        source = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        lexer.write_text(source)
        native_model.implicit_line(self.root)
        linked = lexer.read_text()
        self.assertIn("ensures model { implicit.End source.now result }", linked)
        self.assertIn("lexer-ends_inside_a_line-returns-clause-model known = "
                      "terminator_model known.args.source.now _", self.lib.read_text())
        self.assertEqual(port_runtime.erase("lexer", source).split(), port_runtime.erase("lexer", linked).split())

    def test_strings_closed_uses_the_checked_top_context(self):
        name = "lexer/interpolated_string"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        native_model.contexts(self.root)
        linked = target.read_text()
        self.assertIn("ensures model { contexts.Top state.now result }", linked)
        self.assertIn("ensures model { contexts.Closed state.now result }", linked)
        self.assertIn("ensures model { textcontext.Text state.now result }", linked)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("context_model known.args.state.now _"), 2)
        self.assertIn("strings_closed_model known.args.state.now _ known.top.result known.top.ensures.model", proof)
        self.assertIn("text_model known.args.state.now _ (known.top.result, known.top.ensures.model,", proof)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_field_context_links_the_active_part_depth_and_top(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.contexts(self.root)
        native_model.field_context(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        for clause in ("IsField context", "Level context depth", "Field state.now"):
            self.assertIn(f"ensures model {{ fieldcontext.{clause} result }}", linked)
        self.assertIn("is_field-returns-clause-model known = is_field_model", proof)
        self.assertIn("known.is_field.result known.is_field.ensures.model", proof)
        self.assertIn("field_model known.args.state.now _ known.top.result known.top.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", linked).split())

    def test_replacement_updates_the_live_slot_and_preserves_the_opening_offset(self):
        source = self.root / "src/lexer/interpolated_string.rt"
        source.parent.mkdir()
        original = (native_model.link.RATTLE / "src/lexer/interpolated_string.rt").read_text()
        source.write_text(original)
        native_model.replace_contexts(self.root)
        linked = source.read_text()
        proof = self.lib.read_text()
        for clause in ("Change context depth fields part result", "Unterminated context result",
                       "Replace state.old state.new context"):
            self.assertIn(f"ensures model {{ replacecontext.{clause} }}", linked)
        for name, lemma in (("with_part", "change"), ("unterminated", "unterminated"), ("replace_top", "replace")):
            self.assertIn(f"{name}-returns-clause-model known = {lemma}_model", proof)
        self.assertEqual(port_runtime.erase("lexer/interpolated_string", original).split(),
                         port_runtime.erase("lexer/interpolated_string", linked).split())

    def test_saving_indent_and_context_matches_the_whole_state(self):
        (self.root / "src/lexer").mkdir()
        stacks = [("indentation", "Indent", "save_indent", ""),
                  ("interpolated_string", "Context", "save_context", " context")]
        for file, *_ in stacks:
            path = f"src/lexer/{file}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.save_stacks(self.root)
        proof = self.lib.read_text()
        for file, clause, name, extra in stacks:
            path = f"src/lexer/{file}.rt"
            source = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertIn(f"ensures model {{ saves.{clause} state.old state.new{extra} }}", linked)
            suffix = " known.args.context" if extra else ""
            self.assertIn(f"{name}_model known.args.state.old known.args.state.new{suffix} known.requires", proof)
            self.assertEqual(port_runtime.erase(f"lexer/{file}", source).split(),
                             port_runtime.erase(f"lexer/{file}", linked).split())

    def test_indent_columns_cover_width_errors_form_feed_and_joined_lines(self):
        name = "lexer/indentation"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        native_model.columns(self.root)
        linked = target.read_text()
        self.assertIn("ensures model { columns.Advance column byte pos result }", linked)
        self.assertIn("ensures model { columns.Final scan result }", linked)
        proof = self.lib.read_text()
        for branch in ("-then-tab_as_one-gt2147483647", "-then-byte-eq12", ""):
            self.assertIn(f"advance-returns{branch}-clause-model known = advance_model", proof)
        self.assertIn("final_column-returns-clause-model known = final_model known.args.scan", proof)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_indent_step_tracks_both_continuation_and_column_returns(self):
        name = "lexer/indentation"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        native_model.columns(self.root)
        native_model.scan_step(self.root)
        linked = target.read_text()
        self.assertIn("ensures model { leadstep.Step source.now scan result }", linked)
        proof = self.lib.read_text()
        for branch in ("-then-source-eq92", "-in_err-end", "-in_err-column", ""):
            self.assertIn(f"scan_step-returns{branch}-clause-model known = step_model", proof)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_line_start_checks_blank_lines_and_both_stack_transitions(self):
        name = "lexer/indentation"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        native_model.line_start(self.root)
        linked = target.read_text()
        self.assertIn("ensures model { linestart.Checked source.now state.old state.new result }", linked)
        proof = self.lib.read_text()
        for branch in ("-in_err-scan", "-then-next-eq35", "-then-tab_to_eight-tab_to_eight", ""):
            self.assertIn(f"lex_line_start-returns{branch}-clause-model known = line_start_model", proof)
        self.assertIn("known.lex_indent.ensures.model", proof)
        self.assertIn("known.lex_dedents.ensures.model.1", proof)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_leading_whitespace_tracks_success_failure_and_both_loop_exits(self):
        name = "lexer/indentation"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        inv = self.root / "proofs/Invariants.antt"
        inv.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        self.lib.write_text((native_model.link.RATTLE / "proofs/Lib.antt").read_text())
        native_model.leading(self.root)
        linked = target.read_text()
        self.assertIn("ensures model { leading.Checked source.now start result }", linked)
        self.assertIn("TrackScan now.source.now now.args.start now.scan", inv.read_text())
        proof = self.lib.read_text()
        self.assertIn("enter_scan known.args.source.now known.args.start known.width.result", proof)
        self.assertIn("known.space_prefix-end.ensures.value.3", proof)
        self.assertIn("known.loop-scan.invariant.0 known.scan_step-scan.ensures.model", proof)
        for ending in ("init", "preserved"):
            self.assertEqual(proof.count(f"lexer-indentation-scan_indentation-loop-scan-{ending} known ="), 1)
        self.assertIn("indentation.initial", proof)
        self.assertIn("indentation.more", proof)
        self.assertIn("elim known.not-then-end-len.branch", proof)
        for branch in ("-in_err-scan", ""):
            self.assertIn(f"scan_indentation-returns{branch}-clause-model known = leading_model", proof)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_indent_uses_the_saved_stack_and_push_only_on_success(self):
        name = "lexer/indentation"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        native_model.indent(self.root)
        linked = target.read_text()
        self.assertIn("ensures model { indent.Lex state.old state.new column start end result }", linked)
        proof = self.lib.read_text()
        for branch in ("-then-levels-ge99", "-then-tab_as_one-tab_as_one", ""):
            self.assertIn(f"lex_indent-returns{branch}-clause-model known = indent_model", proof)
        self.assertEqual(proof.count("known.save_indent.ensures.model, known.push.ensures.model"), 1)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_restoring_indentation_covers_the_base_and_stacked_columns(self):
        name = "lexer/indentation"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        native_model.restore_indent(self.root)
        linked = target.read_text()
        self.assertIn("ensures model { restore.Restore state.old state.new }", linked)
        proof = self.lib.read_text()
        for path in ("-then-levels-eq0", ""):
            self.assertIn(f"lexer-indentation-restore_indent-returns{path}-clause-model known = "
                          "restore_model known.args.state.old known.args.state.new", proof)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_indentation_preserves_the_string_context_stack(self):
        name = "lexer/indentation"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        native_model.indentation_context(self.root)
        linked = target.read_text()
        for fn in ("save_indent", "restore_indent", "lex_indent", "lex_dedents", "lex_line_start"):
            contract = linked.split(f"fn {fn}(", 1)[1].split("\n{\n", 1)[0]
            self.assertIn("state.new.context_levels ≡ state.old.context_levels", contract)
            self.assertIn("state.new.contexts ≡ state.old.contexts", contract)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_each_dedent_uses_the_restored_column_and_pushed_token(self):
        invariants = self.root / "proofs/Invariants.antt"
        original = (native_model.link.RATTLE / "proofs/Invariants.antt").read_text()
        invariants.write_text(original)
        self.lib.write_text((native_model.link.RATTLE / "proofs/Lib.antt").read_text())
        native_model.dedent_loop(self.root)
        linked = invariants.read_text()
        self.assertIn("TrackDedents now.args.state.old now.state.old now.args.column now.args.at", linked)
        self.assertIn("now.state.old.context_levels ≡ now.args.state.old.context_levels", linked)
        self.assertIn("now.state.old.contexts ≡ now.args.state.old.contexts", linked)
        self.assertIn("Dedents now.args.state.old.tokens now.state.old.tokens now.args.at", linked)
        self.assertIn("loop-state-measure = λ now. now.state.levels + min now.state.indent.tab_to_eight 1", linked)
        proof = self.lib.read_text()
        self.assertIn("enter_dedents known.args.state.old known.args.column known.args.at", proof)
        self.assertIn("pop_indent known.args.state.old known.loop-state.state known.borrow-restore_indent.new", proof)
        self.assertIn("known.restore_indent.ensures.model known.push.ensures.model", proof)
        for ending in ("init", "preserved"):
            self.assertEqual(proof.count(f"lexer-indentation-lex_dedents-loop-state-{ending} known ="), 1)
        self.assertIn("indentation.pending", proof)
        self.assertIn("indentation.popped", proof)

    def test_dedent_exit_compares_both_tab_counts_and_the_returned_state(self):
        name = "lexer/indentation"
        target = self.root / f"src/{name}.rt"
        target.parent.mkdir()
        original = (native_model.link.RATTLE / f"src/{name}.rt").read_text()
        target.write_text(original)
        native_model.dedents(self.root)
        linked = target.read_text()
        self.assertIn("ensures model { dedents.Checked state.old state.new column at result }", linked)
        proof = self.lib.read_text()
        for path in ("-then-tab_to_eight-tab_to_eight", "-then-tab_as_one-tab_as_one", ""):
            self.assertIn(f"lexer-indentation-lex_dedents-returns{path}-clause-model known = "
                          "dedent_model known.args.state.old known.args.state.new known.args.column known.args.at _ "
                          "known.loop-state.state known.loop-state.invariant.0", proof)
        self.assertEqual(port_runtime.erase(name, original).split(), port_runtime.erase(name, linked).split())

    def test_finish_uses_each_newline_path_and_the_state_after_dedents(self):
        lexer = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        lexer.write_text(original)
        native_model.finish(self.root)
        linked = lexer.read_text()
        self.assertIn("ensures model { finish.Checked source.now state result }", linked)
        proof = self.lib.read_text()
        self.assertEqual(proof.count("finish_lexer known.args.source.now known.args.state _"), 4)
        self.assertEqual(proof.count("known.strings_closed.ensures.model"), 4)
        self.assertEqual(proof.count("elim known.if-line_has_token.branch"), 2)
        self.assertEqual(proof.count("elim quiet.if-ends_inside_a_line.branch"), 2)
        self.assertEqual(proof.count("known.borrow-lex_dedents.new, known.lex_dedents.result"), 2)
        self.assertIn("inr (known.borrow-push-2.new, grind default_tactic, grind default_tactic, "
                      "refl, grind default_tactic)", proof)
        self.assertEqual(port_runtime.erase("lexer", original).split(), port_runtime.erase("lexer", linked).split())

    def test_token_emission_uses_the_state_returned_by_push(self):
        source = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        source.write_text(original)
        native_model.emission(self.root)
        linked = source.read_text()
        self.assertIn("ensures model { emission.Push state.old state.new kind start end }", linked)
        self.assertIn("ensures model { emission.Emit state.old state.new kind end }", linked)
        self.assertEqual(linked.count("as emission"), 1)
        proof = self.lib.read_text()
        self.assertIn("known.args.end known.borrow-push.new known.push.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer", original).split(), port_runtime.erase("lexer", linked).split())

    def test_comment_emission_uses_the_scanned_end_and_old_position(self):
        (self.root / "src/lexer").mkdir()
        for file in ("lexer", "lexer/cursor"):
            path = f"src/{file}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.emission(self.root)
        native_model.comments(self.root)
        proof = self.lib.read_text()
        self.assertIn("known.scan_comment-end.result known.borrow-push.new known.requires", proof)
        self.assertIn("known.scan_comment-end.ensures.model known.push.ensures.model", proof)
        for file, clause in (("lexer", "Checked source.now state.old state.new"),
                             ("lexer/cursor", "Scan source.now start result")):
            path = f"src/{file}.rt"
            source = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertIn(f"ensures model {{ comments.{clause} }}", linked)
            self.assertEqual(port_runtime.erase(file, source).split(), port_runtime.erase(file, linked).split())

    def test_token_dispatch_links_trivia_names_numbers_quotes_and_operators(self):
        lexer = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        lexer.write_text(original)
        native_model.lex_token(self.root)
        linked = lexer.read_text()
        self.assertIn("ensures model { trivia.Checked source.now state.old state.new result }", linked)
        proof = self.lib.read_text()
        for path in ("-then-not-starts_number", "-in_err-end", "-in_34", "-then-is_quote",
                     "-in_err-end-2", "-else-starts_name", ""):
            self.assertIn(f"lexer-lex_token-returns{path}-clause-model known = token_model", proof)
        self.assertEqual(proof.count("known.element-source.value known.requires known.element-source.is"), 7)
        dot = proof.split("lexer-lex_token-returns-then-not-starts_number-clause-model known =", 1)[1]
        self.assertIn("λ _. known.lex_operator.ensures.model", dot.split("\n\npub ", 1)[0])
        other = proof.split("lexer-lex_token-returns-else-starts_name-clause-model known =", 1)[1]
        self.assertIn("λ _. known.lex_operator-else-starts_name.ensures.model", other.split("\n\npub ", 1)[0])
        self.assertIn("known.not-then-byte-eq46-then-byte-eq46.branch", proof)
        self.assertIn("known.lex_number-end.ensures.model", proof)
        self.assertIn("Err known.in_err-end.field-0, known.in_err-end.is, (grind default_tactic, refl)", proof)
        self.assertIn("num.lex_number-end.ensures.model", proof)
        self.assertIn("Ok num.in_ok-end.field-0, num.in_ok-end.is", proof)
        self.assertIn("num.emit.ensures.model, refl, grind only num.emit.ensures.value", proof)
        self.assertIn("hash.lex_comment.ensures.model", proof)
        self.assertIn("line.lex_newline.ensures.model", proof)
        self.assertIn("known.lex_name-end.ensures.model", proof)
        self.assertIn("Err known.in_err-end-2.field-0, known.in_err-end-2.is, (known.end-state, refl)", proof)
        self.assertIn("name.lex_name-end.ensures.model", proof)
        self.assertIn("name.lex_name-end.ensures.progress _ name.in_ok-end-2.is", proof)
        self.assertIn("name.keyword-then-starts_name.ensures.model", proof)
        self.assertIn("name.emit-then-starts_name.ensures.model", proof)
        self.assertIn("plain known.scan_prefix-quote_at.result known.scan_prefix-quote_at.ensures.value", proof)
        self.assertIn("known.lex_quoted.ensures.model", proof)
        self.assertIn("known.lex_quoted-then-is_quote.ensures.model", proof)
        ordinary = proof.split("lexer-lex_token-returns-clause-model known =", 1)[1]
        self.assertIn("λ mark. elim known.after-if-byte-ge48.branch", ordinary)
        for case in ("num.after-if-byte-ge48-2.branch", "hash.in_35.is", "line.in_10.is",
                     "word.in_default.is", "name.in_default.is"):
            self.assertIn(f"absurd (grind only (mark, {case}))", ordinary)
        self.assertIn("known.scan_prefix-quote_at.ensures.model", proof)
        self.assertIn("known.is_quote.ensures.model", proof)
        self.assertIn("word.prefix_letter.ensures.model", proof)
        self.assertIn("scan.scan_prefix-quote_at.ensures.model", proof)
        self.assertIn("scan.byte_at.ensures.model", proof)
        self.assertIn("scan.is_quote.ensures.model", proof)
        self.assertIn("word.scan_name-end.ensures.model", proof)
        self.assertIn("word.keyword.ensures.model", proof)
        self.assertIn("word.emit-then-byte-eq95.ensures.model", proof)
        self.assertIn("word.emit-then-byte-eq95.ensures.value", proof)
        self.assertIn("name.emit-then-starts_name.ensures.value", proof)
        self.assertEqual(port_runtime.erase("lexer", original).split(), port_runtime.erase("lexer", linked).split())

    def test_lex_code_composes_line_start_blank_scan_and_optional_dispatch(self):
        lexer = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        lexer.write_text(original)
        native_model.lex_token(self.root)
        native_model.lex_code(self.root)
        linked = lexer.read_text()
        self.assertIn("ensures model { code.Checked source.now state.old state.new result }", linked)
        proof = self.lib.read_text()
        for path in ("-in_err-lex_line_start", "-in_err-pos", ""):
            self.assertIn(f"lexer-lex_code-returns{path}-clause-model known = code_model", proof)
        self.assertEqual(proof.count("elim known.after-if-at_line_start.branch"), 2)
        self.assertEqual(proof.count("line.lex_line_start.ensures.model"), 2)
        self.assertEqual(proof.count("line.lex_line_start.ensures.context"), 2)
        self.assertIn("more.lex_token.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer", original).split(), port_runtime.erase("lexer", linked).split())

    def test_lex_step_uses_the_same_context_and_result_in_both_modes(self):
        lexer = self.root / "src/lexer.rt"
        original = (native_model.link.RATTLE / "src/lexer.rt").read_text()
        lexer.write_text(original)
        native_model.lex_code(self.root)
        native_model.lex_step(self.root)
        linked = lexer.read_text()
        self.assertIn("ensures model { lexstep.Step source.now state.old state.new result }", linked)
        proof = self.lib.read_text()
        self.assertIn("lexer-lex_step-returns-clause-model known = lex_step_model", proof)
        self.assertIn("known.text_context.result known.text_context.ensures.model", proof)
        self.assertIn("elim known.match-text_context.branch", proof)
        self.assertIn("text.in-Some.field-0, text.in-Some.is", proof)
        self.assertIn("text.value-is, text.lex_text.ensures.model", proof)
        self.assertIn("run.lex_code.ensures.model", proof)
        self.assertEqual(port_runtime.erase("lexer", original).split(), port_runtime.erase("lexer", linked).split())

    def test_newline_proof_uses_width_depth_and_appended_token(self):
        (self.root / "src/lexer").mkdir()
        for file in ("lexer", "lexer/cursor"):
            path = f"src/{file}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.emission(self.root)
        native_model.newlines(self.root)
        proof = self.lib.read_text()
        for branch in ("", "-then-byte_at-eq10", "-then-is_line_end"):
            self.assertIn(f"lexer-cursor-line_end_width-returns{branch}-clause-model known = line_width", proof)
        self.assertIn("known.end.result known.after-if-depth-eq0.kind known.borrow-push.new", proof)
        self.assertIn("known.line_end_width.ensures.model known.push.ensures.model", proof)
        for file, clause in (("lexer", "Checked source.now state.old state.new"),
                             ("lexer/cursor", "Width source.now pos result")):
            path = f"src/{file}.rt"
            source = (native_model.link.RATTLE / path).read_text()
            linked = (self.root / path).read_text()
            self.assertIn(f"ensures model {{ newlines.{clause} }}", linked)
            self.assertEqual(port_runtime.erase(file, source).split(), port_runtime.erase(file, linked).split())

    def test_blanks_links_both_success_and_continuation_failure(self):
        name = "lexer/cursor"
        (self.root / "src/lexer").mkdir()
        for file in ("lexer", name):
            path = f"src/{file}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_model.newlines(self.root)
        proof = self.lib.read_text()
        self.assertIn("blanks_model known.args.source.now known.args.start _ "
                      "(lexer-cursor-scan_blanks-returns known)", proof)
        self.assertIn("scan_blanks-returns-in_err-pos-clause-model known = blanks_model", proof)
        path = f"src/{name}.rt"
        source = (native_model.link.RATTLE / path).read_text()
        linked = (self.root / path).read_text()
        self.assertIn("ensures model { blanks.Scan source.now start result }", linked)
        self.assertEqual(port_runtime.erase(name, source).split(), port_runtime.erase(name, linked).split())

    def test_inserts_proof_only_in_named_function(self):
        source = "ghost { use Rattle.seedbed_python.specs as specs };\n\n"
        source += WIDEN.replace("widen", "other") + "\n" + WIDEN
        self.source.write_text(source)
        self.link()
        linked = self.source.read_text()
        self.assertIn(WIDEN.replace("widen", "other"), linked)
        self.assertIn("ensures model { direct.Widen value result }", linked)
        self.assertEqual(port_runtime.erase("parser/action", source), port_runtime.erase("parser/action", linked))
        self.assertIn("parser-action-widen-returns-clause-model-goal", self.lib.read_text())

    def test_declines_a_changed_or_ambiguous_signature(self):
        for body in [WIDEN.replace("widen", "other"), WIDEN.replace("#[total]", ""), WIDEN * 2]:
            self.source.write_text(body)
            with self.assertRaisesRegex(ValueError, "total definition"):
                self.link()
            self.assertEqual(body, self.source.read_text())

    def test_keeps_the_existing_return_proof_and_other_clauses(self):
        body = WIDEN.replace("value }\n{", "value }\n    ensures bound { value ≤ result }\n{")
        source = "ghost { use Rattle.seedbed_python.specs as specs };\n\n" + body
        self.source.write_text(source)
        native_model.contract(self.root, "parser/action", "widen", "value", "result ≡ value",
                              "Widen", "widen", specs="Inputs", reuse=True)
        linked = self.source.read_text()
        self.assertIn("ensures { result ≡ value }", linked)
        self.assertIn("ensures bound { value ≤ result }", linked)
        self.assertIn("ensures model { inputs.Widen value result }", linked)
        self.assertIn("(parser-action-widen-returns known)", self.lib.read_text())
        self.assertEqual(port_runtime.erase("parser/action", source), port_runtime.erase("parser/action", linked))

    def test_constant_has_no_argument_projection(self):
        body = WIDEN.replace("widen(value: u32)", "empty()").replace("≡ value", "≡ 0").replace("value as usize", "0")
        source = "ghost { use Rattle.seedbed_python.specs as specs };\n\n" + body
        self.source.write_text(source)
        native_model.contract(self.root, "parser/action", "empty", "", "result ≡ 0",
                              "Empty", "empty_model", specs="Storage")
        linked = self.source.read_text()
        self.assertIn("ensures model { storage.Empty result }", linked)
        self.assertIn("empty_model _ (grind default_tactic)", self.lib.read_text())
        self.assertNotIn("known.args", self.lib.read_text())
        self.assertEqual(port_runtime.erase("parser/action", source), port_runtime.erase("parser/action", linked))

    def test_links_each_return_path_of_parser_setup(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        native_model.start_parser(self.root)
        linked = source.read_text()
        self.assertIn("ensures model { setup.Start tokens.now result }", linked)
        self.assertIn("ensures model { setup.Start tokens result }", linked)
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", linked).split())
        proof = self.lib.read_text()
        self.assertEqual(proof.count("start_model known.args.tokens.now"), 3)
        self.assertEqual(proof.count("start_model known.args.tokens _"), 3)
        self.assertEqual(proof.count("from Rattle.seedbed_python.specs.Setup use start_model\n"), 1)
        self.assertNotIn("string_openers", proof)
        self.assertNotIn("prepare_format", proof)
        self.assertIn("returns-then-len-gt1431655765-clause-model-goal", proof)
        self.assertIn("returns-then-not-ends_with_end_of_file-clause-model-goal", proof)

    def test_links_the_full_parser_state_and_budget(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        native_model.depth(self.root)
        linked = source.read_text()
        self.assertEqual(linked.count("use Rattle.seedbed_python.specs.Depth as depth"), 1)
        self.assertIn("depth.Offset state.now pos result", linked)
        self.assertIn("depth.Descend state.now pos budget result", linked)
        self.assertIn("descend_model known.args.state.now known.args.pos known.args.budget", self.lib.read_text())
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", linked).split())

    def test_links_lookahead_and_optional_consumption(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        native_model.lookahead(self.root)
        linked = source.read_text()
        self.assertEqual(linked.count("use Rattle.seedbed_python.specs.Lookahead as lookahead"), 1)
        for name in ("at", "optional", "forced"):
            self.assertIn(f"lookahead.{name.capitalize()} state.now pos kind result", linked)
            self.assertIn(f"{name}_model known.args.state.now known.args.pos known.args.kind", self.lib.read_text())
        self.assertEqual(port_runtime.erase("parser", original).split(), port_runtime.erase("parser", linked).split())

    def test_links_inline_predicates_with_and_without_existing_contracts(self):
        source = self.root / "src/parser/expression.rt"
        original = (native_model.link.RATTLE / "src/parser/expression.rt").read_text()
        source.write_text(original)
        for name, suffix, args in (
            ("can_try_primary", ", budget: usize", ("state.now", "pos", "budget")),
            ("ends_expression", "", ("state.now", "pos")),
        ):
            signature = f"fn {name}(state: &Parser, pos: usize{suffix}) -> bool"
            native_model.paths(self.root, "parser/expression", name, signature, "Guards",
                               f"Model-{name}", f"link-{name}", (), args)
            self.assertIn(f"parser-expression-{name}-returns-clause-model-goal", self.lib.read_text())
            self.assertIn(f"#[inline]\n#[total]\n{signature}\n", source.read_text())
        linked = source.read_text()
        self.assertEqual(linked.count("use Rattle.seedbed_python.specs.Guards as guards"), 1)
        self.assertIn("guards.Model-ends_expression state.now pos result", linked)
        self.assertEqual(port_runtime.erase("parser/expression", original).split(),
                         port_runtime.erase("parser/expression", linked).split())

    def test_chains_short_circuit_lookahead_in_source_order(self):
        labels = {"Dot": "dot", "Lpar": "left", "Equal": "eq"}
        positive, choices = native_guards.chain(list(labels), labels, False)
        self.assertEqual(positive.count(" ⊎ "), 2)
        self.assertEqual(choices, "(either (probe s p model.dot) (either (probe s p model.left) (probe s p model.eq)))")
        negative, gates = native_guards.chain(list(labels), labels, True)
        self.assertEqual(negative.count("¬ Has"), 3)
        self.assertIn("Dot) × ((¬ Has state.tokens pos rt.token-TokenKind.Lpar)", negative)
        self.assertEqual(gates, "(unless (probe s p model.dot) (unless (probe s p model.left) (absent (probe s p model.eq))))")
        proof = native_guards.proof("stop", "later.stop", 65, positive, choices)
        self.assertIn("65 ≤ budget", proof)
        self.assertIn("gated 65 (count d)", proof)
        self.assertIn("(later.stop s p d)", proof)

    def test_expression_start_table_covers_both_answers_and_the_early_exit(self):
        source = self.root / "src/parser.rt"
        original = (native_model.link.RATTLE / "src/parser.rt").read_text()
        source.write_text(original)
        specs = self.root / "specs"
        specs.mkdir()
        labels = {name: name.lower() for name in (*native_guards.EXPRESSION_STARTS, "KwPass", "EndOfFile")}
        native_guards.expression(self.root, labels, native_model.paths)
        table = (specs / "ExpressionTable.antt").read_text()
        self.assertIn("blocked rt.token-TokenKind.Star = false", table)
        self.assertIn("model.kwpass ↦ done false", table)
        self.assertIn("model.kwnone ↦ done true", table)
        self.assertEqual(table.count("decision model."), len(labels))
        proof = self.lib.read_text()
        self.assertIn("expressionstart.Checked state.now pos budget result", source.read_text())
        self.assertEqual(proof.count("known = expression_model "), 2)
        self.assertIn("elim miss.matches!in_default.is", proof)
        self.assertIn("grind only (rest.is, miss.value-is)", proof)
        self.assertEqual(port_runtime.erase("parser", original).split(),
                         port_runtime.erase("parser", source.read_text()).split())
        del labels["Star"]
        with self.assertRaisesRegex(ValueError, "unknown expression starts.*Star"):
            native_guards.expression_table(labels)

    def test_selects_qualified_follow_enums(self):
        types = {"Follow": [
            ("parser-lambda-Follow", "LF", {"Comma": "lc", "Colon": "colon"}),
            ("parser-parameter-Follow", "PF", {"Comma": "pc", "Rpar": "rpar"}),
        ]}
        labels = {"Comma": "comma", "Colon": "colon", "Rpar": "rpar"}
        proof = native_guards.selector("lambda", "lambda-follows", "impl.follows", "Follow", types, labels)
        self.assertIn("which ≡ project.parser-lambda-Follow w", proof)
        self.assertIn("model.lc = (probe s p model.comma)", proof)
        self.assertNotIn("parser-parameter", proof)
        self.assertNotIn("rpar", proof)

    def test_import_statements_also_start_with_from(self):
        types = {"KeywordStatement": [
            ("parser-statement-KeywordStatement", "Keyword", {"Return": "ret", "Import": "imp"}),
        ]}
        labels = {"KwReturn": "r", "KwImport": "i", "KwFrom": "f"}
        proof = native_guards.selector("statement", "starts", "impl.starts", "KeywordStatement", types, labels)
        self.assertIn("abbrev pub holds-starts", proof)
        self.assertIn("pub check-starts", proof)
        self.assertIn("model.ret = (probe s p model.r)", proof)
        self.assertIn("model.imp = (either (probe s p model.i) (probe s p model.f))", proof)

    def test_links_the_full_range_and_the_reverse_scan_with_its_own_argument_order(self):
        source = self.root / "src/parser.rt"
        for path in (source, self.source):
            path.write_text((native_model.link.RATTLE / path.relative_to(self.root)).read_text())
        native_model.spans(self.root)
        self.assertIn("spans.Last state.now end start result", source.read_text())
        self.assertIn("spans.End state.now start end result", source.read_text())
        self.assertIn("spans.Range state.now start end result", self.source.read_text())
        self.assertIn("last_model known.args.state.now known.args.end known.args.start _ "
                      "(parser-last_solid_end-returns known)", self.lib.read_text())
        for path in (source, self.source):
            file = str(path.relative_to(self.root / "src").with_suffix(""))
            original = (native_model.link.RATTLE / path.relative_to(self.root)).read_text()
            self.assertEqual(port_runtime.erase(file, original).split(), port_runtime.erase(file, path.read_text()).split())

    def test_links_both_method_exits_and_both_tree_states(self):
        source = self.root / "src/tree.rt"
        original = (native_model.link.RATTLE / "src/tree.rt").read_text()
        source.write_text(original)
        native_model.arena(self.root)
        linked = source.read_text()
        self.assertIn("use Rattle.seedbed_python.specs.Arena as arena };\n\nimpl Tree {", linked)
        self.assertIn("        ensures model { arena.Push self.old self.new node result }", linked)
        proof = self.lib.read_text()
        for branch in ("-else-try_from", ""):
            self.assertIn(f"tree-impl-Tree-push-returns{branch}-clause-model-goal", proof)
        self.assertEqual(proof.count("push_model known.args.self.old known.args.self.new known.args.node"), 2)
        self.assertEqual(port_runtime.erase("tree", original).split(), port_runtime.erase("tree", linked).split())

    def test_composes_mutating_calls_and_propagates_both_finish_outcomes(self):
        original = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(original)
        native_model.actions(self.root)
        linked = self.source.read_text()
        for action in ("Add", "Finish", "FinishSolid"):
            self.assertIn(f"actions.{action} state.old state.new kind start end result", linked)
        self.assertIn("actions.Installed state.old state.new kind range result", linked)
        self.assertIn("actions.Inserted state.old state.new literal unicode result", linked)
        proof = self.lib.read_text()
        self.assertIn("installed_model known.args.state.old known.args.state.new known.args.kind known.args.range "
                      "_ known.borrow-push.new known.push.ensures.model", proof)
        self.assertIn("known.push.ensures.value, eq", proof)
        self.assertIn("inserted_model known.args.state.old known.args.state.new known.args.literal known.args.unicode "
                      "_ known.add_with_range.ensures.model", proof)
        self.assertIn("known.node_range-range.ensures.model known.push.ensures.model", proof)
        self.assertEqual(proof.count("known.add_node-node.result known.add_node-node.ensures.model"), 2)
        self.assertIn("parser-action-finish-returns-in_err-node-clause-model-goal", proof)
        self.assertIn("parser-action-finish_solid-returns-in_err-node-clause-model-goal", proof)
        self.assertEqual(proof.count("known.start_offset.result known.last_solid_end.result known.borrow-push.new "
                                     "known.push-node.result known.start_offset.ensures.model "
                                     "known.last_solid_end.ensures.model known.push-node.ensures.model "
                                     "(grind only (known.track_pattern-patterns.ensures.model.0, known.end-state))"), 2)
        self.assertEqual(port_runtime.erase("parser/action", original).split(),
                         port_runtime.erase("parser/action", linked).split())

    def test_statement_branches_retain_the_state_at_each_failed_list(self):
        source = self.root / "src/parser/compound.rt"
        original = (native_model.link.RATTLE / "src/parser/compound.rt").read_text()
        source.write_text(original)
        native_actions.attach(self.root, native_model.paths)
        linked = source.read_text()
        self.assertEqual(port_runtime.erase("parser/compound", original).split(),
                         port_runtime.erase("parser/compound", linked).split())
        proof = self.lib.read_text()
        for kind in ("If", "While"):
            self.assertIn(f"actionplan.{kind} state.old state.new pos head.now orelse.now end result", linked)
            for suffix in ("-in_err-body", "-in_err-orelse", ""):
                goal = f"parser-compound-finish_{kind.lower()}-returns{suffix}-clause-model"
                term = proof.split(f"{goal} known = ", 1)[1].split("\npub ", 1)[0]
                self.assertIn("known.deref.result.now known.args.head.now.body", term)
                self.assertEqual("known.finish_solid.ensures.model" in term, not suffix)
                self.assertEqual("(refl, known.end-state)" in term, bool(suffix))
                self.assertEqual("change_list known.borrow-add_list.new known.borrow-add_list-2.new" in term,
                                 suffix != "-in_err-body")
        self.assertIn("compoundactions.For state.old state.new pos parts.now orelse.now end result", linked)
        self.assertIn("compoundactions.Try state.old state.new pos parts.now tail.now result", linked)
        self.assertIn("way.in-Plain.is, way.kind-is, known.finish_solid.ensures.model", proof)
        self.assertIn("way.in-Async.is, way.kind-is, known.finish_solid.ensures.model", proof)
        self.assertEqual(proof.count("way.if-star.is, way.kind-is, known.finish_solid.ensures.model"), 2)
        for index, field in enumerate(("body", "handlers", "orelse", "finalbody"), 1):
            goal = f"parser-compound-finish_try-returns-in_err-{field}-clause-model"
            term = proof.split(f"{goal} known = ", 1)[1].split("\npub ", 1)[0]
            self.assertEqual(term.count("change_list "), index)
            self.assertIn(f"known.in_err-{field}.is", term)
            self.assertIn("(refl, known.end-state)", term)
            self.assertNotIn("known.finish_solid", term)

    def test_span_actions_distinguish_vector_reads_and_arena_updates(self):
        names = ("parser/definition", "parser/expression")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_actions.spans(self.root, native_model.paths)
        for name in names:
            path = f"src/{name}.rt"
            self.assertEqual(port_runtime.erase(name, (native_model.link.RATTLE / path).read_text()).split(),
                             port_runtime.erase(name, (self.root / path).read_text()).split())
        proof = self.lib.read_text()
        self.assertIn("known.borrow-add_list-5.new known.deref-4.result.now known.args.parts.now.type_params", proof)
        self.assertIn("known.borrow-add_list-4.new known.args.decorators.now known.args.decorators.now", proof)
        self.assertEqual(proof.count("known.add_cmp_operators-ops.ensures.model"), 3)
        self.assertEqual(proof.count("change_list known.borrow-add_cmp_operators.new known.borrow-add_list.new"), 2)
        self.assertEqual(proof.count("known.finish.ensures.model"), 1)
        self.assertEqual(proof.count("known.finish_solid.ensures.model"), 1)

    def test_argument_records_keep_vectors_optionals_and_both_class_types(self):
        names = ("parser/action", "parser/pattern", "parser/definition")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_actions.arguments(self.root, native_model.paths)
        for name in names:
            path = f"src/{name}.rt"
            self.assertEqual(port_runtime.erase(name, (native_model.link.RATTLE / path).read_text()).split(),
                             port_runtime.erase(name, (self.root / path).read_text()).split())
        actions = self.source.read_text()
        self.assertIn("argumentvalues.Pair arg value result", actions)
        self.assertIn("argumentvalues.Slash plain_names names_with_defaults result", actions)
        self.assertIn("argumentvalues.Star vararg kwonlyargs kwarg result", actions)
        self.assertIn("argumentvalues.Parts result", actions)
        patterns = (self.root / "src/parser/pattern.rt").read_text()
        self.assertIn("argumentvalues.Pattern result", patterns)
        self.assertIn("argumentvalues.Empty result", patterns)
        self.assertIn("known.empty_pairs.result known.empty_pairs.ensures.model", self.lib.read_text())
        self.assertIn("argumentvalues.Class arguments result", (self.root / "src/parser/definition.rt").read_text())

    def test_default_and_pattern_loops_distinguish_skipping_from_retaining_none(self):
        names = ("parser/action", "parser/pattern")
        for name in names:
            path = f"src/{name}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        file = self.root / "proofs/Invariants.antt"
        file.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_collect.attach(self.root, native_model.paths)
        for name in names:
            path = f"src/{name}.rt"
            self.assertEqual(port_runtime.erase(name, (native_model.link.RATTLE / path).read_text()).split(),
                             port_runtime.erase(name, (self.root / path).read_text()).split())
        invariants = file.read_text()
        proof = self.lib.read_text()
        for field in ("name", "default", "slot", "present"):
            self.assertIn(f"filter_map collect.{field} (take now.index", invariants)
            self.assertIn(f"collect.keep_item collect.{field} ", proof)
            self.assertEqual(f"collect.drop_item collect.{field} " in proof, field in ("default", "present"))
        self.assertIn("collect.Slots pairs.now result", self.source.read_text())
        self.assertIn("collect.Defaults pairs.now result", self.source.read_text())

    def test_sequence_extension_appends_the_prefix_and_bounds_the_final_vector(self):
        original = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(original)
        file = self.root / "proofs/Invariants.antt"
        file.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_collect.extend(self.root, native_model.paths)
        linked = self.source.read_text()
        self.assertEqual(port_runtime.erase("parser/action", original).split(),
                         port_runtime.erase("parser/action", linked).split())
        self.assertIn("now.items ≡ now.args.items ++ take now.index now.args.more.now", file.read_text())
        self.assertIn("extend.Extend items more.now result", linked)
        self.assertIn("extend.Front first rest.now result", linked)
        proof = self.lib.read_text()
        self.assertIn("known.ranges-loop-index.items-facts.0, known.wide_words.address_space", proof)
        self.assertIn("known.singleton_seq.result known.singleton_seq.ensures.model known.seq_extend.ensures.model", proof)

    def test_list_items_stops_at_requested_count_or_end_of_arena(self):
        original = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(original)
        file = self.root / "proofs/Invariants.antt"
        file.write_text((native_model.link.RATTLE / "proofs/Invariants.antt").read_text())
        native_collect.list_items(self.root, native_model.paths)
        linked = self.source.read_text()
        self.assertEqual(port_runtime.erase("parser/action", original).split(),
                         port_runtime.erase("parser/action", linked).split())
        self.assertIn("listitems.Items state.now list result", linked)
        self.assertIn("take now.offset (drop now.start now.args.state.now.arena.lists)", file.read_text())
        proof = self.lib.read_text()
        self.assertIn("listitems.next_item known.args.state.now.arena.lists", proof)
        self.assertIn("listitems.finished known.args.state.now.arena.lists", proof)

    def test_split_slash_matches_both_returned_vectors_in_both_branches(self):
        original = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(original)
        native_collect.split_slash(self.root, native_model.paths)
        linked = self.source.read_text()
        self.assertEqual(port_runtime.erase("parser/action", original).split(),
                         port_runtime.erase("parser/action", linked).split())
        self.assertIn("slasharguments.Split without_default with_default result", linked)
        proof = self.lib.read_text()
        self.assertIn("way.seq_extend-in-Some.ensures.model", proof)
        self.assertIn("way.pair_defaults.ensures.model", proof)
        self.assertIn("way.new.ensures.value, way.value-is", proof)

    def test_make_arguments_stops_after_each_failed_write(self):
        original = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(original)
        native_actions.make_arguments(self.root, native_model.paths)
        linked = self.source.read_text()
        self.assertEqual(port_runtime.erase("parser/action", original).split(),
                         port_runtime.erase("parser/action", linked).split())
        self.assertIn("buildarguments.Make state.old state.new parts start end result", linked)
        self.assertIn("buildarguments.Empty state.old state.new pos result", linked)
        proof = self.lib.read_text()
        labels = ("posonlyargs", "args", "defaults", "kwonlyargs", "kw_defaults", "")
        for i, label in enumerate(labels):
            suffix = f"-in_err-{label}" if label else ""
            clause = f"make_arguments-returns{suffix}-clause-model known = "
            body = proof.split(clause, 1)[1].split("\n\n", 1)[0]
            self.assertEqual(body.count("known.borrow-add_"), min(i + 1, 5))
            self.assertEqual("known.match-star_etc.branch" in body, i >= 3)
            self.assertEqual("known.add_node.ensures.model" in body, not label)
            self.assertEqual("known.end-state" in body, bool(label))

    def test_each_parameter_grammar_finishes_its_own_node_or_returns_the_error(self):
        names = {"lambda": "Lambda", "parameter": "Parameters"}
        for module in names:
            path = f"src/parser/{module}.rt"
            (self.root / path).write_text((native_model.link.RATTLE / path).read_text())
        native_actions.finish_parameters(self.root, native_model.paths)
        proof = self.lib.read_text()
        for module, name in names.items():
            path = f"src/parser/{module}.rt"
            before = (native_model.link.RATTLE / path).read_text()
            after = (self.root / path).read_text()
            self.assertEqual(port_runtime.erase(f"parser/{module}", before).split(),
                             port_runtime.erase(f"parser/{module}", after).split())
            self.assertIn(f"buildarguments.{name} state.old state.new parts start end result", after)
            for suffix in ("-in_err-node", ""):
                goal = f"parser-{module}-finish_parameters-returns{suffix}-clause-model"
                self.assertIn(f"{goal} known = finish_{name.lower()}_model", proof)
        self.assertEqual(proof.count("known.make_arguments-node.result known.make_arguments-node.ensures.model"), 4)

    def test_model_modules_leave_native_specifications_intact(self):
        project = native_model.link.RATTLE
        modules, exports = native_model.model_modules(project / "specs", select_sign=True)
        self.assertEqual(len(exports), len(set(exports)))
        self.assertIn("ArenaListActions", exports)
        for module in modules:
            text = (project / "linked" / f"{module}.antt").read_text()
            self.assertNotIn("specs.ListActions use Model-", text, module)
        for module in ("Projection", "ListEqual", "ArenaListActions"):
            path = self.root / f"{module}.antt"
            path.touch()
            with self.assertRaisesRegex(SystemExit, f"overwrite native specification {module}"):
                native_model.model_modules(self.root, select_sign=False)
            path.unlink()

    def test_links_the_loop_and_three_failed_conversions_for_each_list(self):
        source = self.root / "src/tree.rt"
        original = (native_model.link.RATTLE / "src/tree.rt").read_text()
        source.write_text(original)
        specs = self.root / "specs"
        specs.mkdir()
        native = (native_model.link.RATTLE / "specs/ListActions.antt").read_text()
        (specs / "ListActions.antt").write_text(native)
        actions = (native_model.link.RATTLE / "src/parser/action.rt").read_text()
        self.source.write_text(actions)
        native_model.arena(self.root)
        native_model.actions(self.root)
        native_lists.attach(self.root, native_model.paths)
        linked = source.read_text()
        self.assertEqual((specs / "ListActions.antt").read_text(), native)
        models = (specs / "ArenaListActions.antt").read_text()
        proof = self.lib.read_text()
        for stem, field, equation in [
            ("list", "lists", "nodes"), ("identifiers", "identifiers", "identifiers"),
            ("optional_list", "optional_lists", "optional"), ("cmp_operators", "cmp_operators", "comparisons"),
        ]:
            self.assertIn(f"arenalistactions.Model-push_{stem} self.old self.new items.now result", linked)
            self.assertIn(f"impl.Tree-push-{stem.replace('_', '-')}-loop\n        t t.{field}", models)
            self.assertIn(f"loops.{equation}", models)
            self.assertEqual(proof.count(f"= push_{stem}_model known.args.self.old"), 4)
            self.assertEqual(f"known.push_{stem}.ensures.value, known.end-state" in proof, stem != "identifiers")
            chain = f"known.borrow-push_{stem}.new known.push_{stem}.ensures.model"
            self.assertEqual(chain in proof, stem != "identifiers")
            self.assertEqual(f"impl.add-{stem.replace('_', '-')}" in models, stem != "identifiers")
        for path in ("-in_err-kwd_patterns", ""):
            self.assertIn(f"parser-pattern-class_node-returns{path}-clause-frame-goal", proof)
        self.assertIn("parser-statement-parse_file-returns-clause-root-goal", proof)
        self.assertEqual(port_runtime.erase("tree", original).split(), port_runtime.erase("tree", linked).split())
        self.assertEqual(port_runtime.erase("parser/action", actions).split(),
                         port_runtime.erase("parser/action", self.source.read_text()).split())
