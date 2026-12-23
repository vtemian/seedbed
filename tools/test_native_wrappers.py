import unittest

import native_comparisons as comparisons
import native_edges as edges
import native_model
import native_nodes as nodes
import native_opening as opening
import native_wrappers as wrappers


class WrapperCalls(unittest.TestCase):
    def test_registered_bodies_and_proven_depths(self):
        rules = wrappers.bodies(native_model.link.RATTLE)
        self.assertEqual(len(rules), 31)
        limits = wrappers.limits(rules)
        self.assertEqual({name for name in rules if limits[name] == 1}, {
            "parse_params", "parse_lambda_params", "parse_maybe_star_pattern", "parse_annotated_rhs",
        })
        self.assertEqual(limits["parse_factor"], 0)
        self.assertEqual(limits["parse_compound_stmt"], 0)
        self.assertIsNone(limits["parse_star_pattern"])

    def test_memoized_rules_keep_the_exact_tag_and_call(self):
        calls = wrappers.memo_bodies(native_model.link.RATTLE)
        self.assertEqual(len(calls), 11)
        self.assertEqual({name for name, (_, op) in calls.items() if op == "left_recursive"},
                         {"parse_t_primary", "parse_primary"})
        group = {name: calls[name] for name in ("parse_bitwise_or", "parse_t_primary")}
        index = {"expression.parse_bitwise_or": ("F", "bitwise", True),
                 "target.parse_t_primary": ("F", "target", False),
                 "target.parse_t_primary.eq_def": ("P", "target-eq", False)}
        code = wrappers.memo_specs(group, index)
        self.assertIn("caller source0.bitwise memoized model.Memoized-bitwise_or-con refl", code)
        self.assertIn("caller source0.target left_recursive model.Memoized-t_primary-con", code)
        self.assertIn("source1.target-eq src s p d k", code)
        self.assertIn("Ready old i d model.Memoized-t_primary-con → Exact", code)

    def test_comparison_order_uses_the_exported_tags_and_threads_misses(self):
        tags = {name: "tag" + name for name in
                ("Eq", "NotEq", "LtE", "Lt", "GtE", "Gt", "NotIn", "In", "IsNot", "Is")}
        file = comparisons.FILE
        source = (native_model.link.RATTLE / f"src/{file}.rt").read_text()
        erased = comparisons.port_runtime.erase(file, source)
        children = comparisons.names(erased, tags)
        with self.assertRaisesRegex(ValueError, "ordered"):
            comparisons.names(erased, dict(reversed(list(tags.items()))))
        index = {f"expression.{child}{ext}": (("P" if ext else "F"), child + ext, False)
                 for child in children for ext in ("", ".eq_def")}
        code = comparisons.specs(children, index)
        self.assertIn("allowed model.tagIsNot) (leaf pair_code view source0.parse_is_bitwise_or", code)
        self.assertIn("h ready model.tagNotIn refl", code)
        self.assertIn("parse_notin_bitwise_or.eq_def src s p b", code)
        self.assertIn("prove pair_code view dispatch sequence equation", code)
        evidence = comparisons.native_choices.evidence(list(children), native_model.choice_evidence)
        self.assertEqual(len(evidence), 20)
        self.assertIn("known.borrow-parse_isnot_bitwise_or.new", evidence[""])
        self.assertIn("known.parse_is_bitwise_or.ensures.model", evidence[""])
        self.assertNotIn("known.parse_is_bitwise_or.", evidence["-in-Some-9"])

    def test_expression_edges_only_parse_after_the_prefix_and_keep_the_child_on_success(self):
        limits = wrappers.limits(wrappers.bodies(native_model.link.RATTLE))
        for name, (_, _, child) in edges.PREFIX.items():
            facts = edges.evidence(name, child, limits, native_model.child_call)
            self.assertEqual("-in_err-budget" in facts, name.startswith("parse_"))
            self.assertNotIn(f"known.{child}", facts["-then-not-at"])
            self.assertIn(f"known.{child}.ensures.", facts[""])
        guard = edges.evidence("parse_guard", "parse_named_expression", limits, native_model.child_call)
        self.assertIn("known.parse_named_expression.ensures.named ready", guard[""])
        for name, (_, _, child) in edges.SUFFIX.items():
            facts = edges.evidence(name, child, limits, native_model.child_call)
            self.assertEqual(set(facts), {"-in_err-found", "-else-found", "-then-at", ""})
            self.assertIn(f"known.borrow-{child}.new", facts["-then-at"])
            self.assertIn(f"known.{child}-found.ensures.", facts[""])
        rules = {key: edges.PREFIX[key] for key in ("parse_star_annotation", "raise_cause")}
        index = {"parameter.parse_star_annotation": ("F", "star_annotation", True),
                 "expression.parse_star_expression": ("F", "star_expr", False),
                 "statement.raise_cause": ("F", "cause", False),
                 "statement.raise_cause.eq_def": ("P", "cause-eq", False),
                 "expression.parse_expression": ("F", "expr", False)}
        code = edges.render(rules, index, limits)
        self.assertIn("prefix model.TokenKind-colon-con", code)
        self.assertIn("source0.star_expr Star", code)
        self.assertIn("source0.expr Expr", code)
        self.assertIn("source1.cause-eq src s p d j", code)

    def test_closing_tokens_are_checked_only_after_a_hit(self):
        limits = wrappers.limits(wrappers.bodies(native_model.link.RATTLE))
        for name, (_, (opening, _), child) in edges.CLOSED.items():
            facts = edges.evidence(name, child, limits, native_model.child_call)
            self.assertEqual("-in_err-budget" in facts, name.startswith("parse_"))
            self.assertIn(f"known.{child}-found.ensures.", facts[""])
            if opening:
                self.assertNotIn(f"known.{child}", facts["-then-not-at"])
            close = "-then-not-at-2" if opening else "-then-not-at"
            self.assertIn(f"known.borrow-{child}.new", facts[close])
            self.assertIn("inr (grind default_tactic)", facts[close])
        self.assertIn("emission ready.0 ready.1", edges.condition("group_inner", limits))
        self.assertIn("star ready.0 ready.1", edges.condition("parse_star_expression", limits))
        self.assertIn("model", edges.condition("parse_name_or_attr", limits))

    def test_opening_proofs_distinguish_exhaustion_and_missing_delimiters(self):
        code = opening.render()
        for name, (_, token, extra) in opening.OPENERS.items():
            rule = "parse-" + name.replace("_", "-")
            self.assertIn(f"Opening impl.{rule} model.TokenKind-{token}-con", code)
            self.assertIn(f".{rule}-eq", code)
            facts = opening.evidence(extra)
            self.assertNotIn("known.at", facts["-in_err-budget"])
            self.assertNotIn("absurd", facts["-then-not-at"])
            self.assertIn("known.if-not-at.is", facts["-then-not-at-2"])
        self.assertIn("-else-value", opening.evidence(opening.OPENERS["dictcomp"][2]))
        self.assertNotIn("-else-value", opening.evidence(opening.OPENERS["genexp"][2]))

    def test_node_builders_only_finish_after_a_successful_child(self):
        bounds = wrappers.limits(wrappers.bodies(native_model.link.RATTLE))
        for name, (_, child, _, token) in nodes.NODES.items():
            facts = nodes.evidence(name, bounds, native_model.child_call, native_model.choice_evidence)
            self.assertEqual("-in_err-budget" in facts, name.startswith("parse_"))
            self.assertEqual("-then-not-at" in facts, token is not None)
            for key, proof in facts.items():
                self.assertEqual("known.finish.ensures.model" in proof, key == "")
                called = key in {"-in_err-found", "-else-found", ""}
                self.assertEqual(f"known.{child}-found.ensures" in proof, called)
                self.assertEqual(".ensures.primary" in proof, called and child == "parse_primary")
                self.assertEqual(".ensures.lookup" in proof, called and token is not None and child != "parse_primary")
        facts = nodes.evidence("await_primary_raw", bounds, native_model.child_call, native_model.choice_evidence)
        self.assertIn("known.parse_primary.ensures.primary", facts[""])
        self.assertNotIn("known.parse_primary.", facts["-in-Some"])
        facts = nodes.evidence("star_expression_raw", bounds, native_model.child_call, native_model.choice_evidence)
        self.assertIn("known.starred-found.ensures.built", facts[""])
        self.assertNotIn("known.parse_expression.", facts["-in-Some"])
        self.assertIn("known.parse_expression.ensures.lookup", facts[""])

    def test_children_need_a_unique_definition_or_local_match(self):
        index = {"lambda.star_parameters": (), "parameter.star_parameters": ()}
        self.assertEqual(wrappers.resolve(index, "lambda", "star_parameters"), "lambda.star_parameters")
        with self.assertRaisesRegex(ValueError, "unique"):
            wrappers.resolve(index, "other", "star_parameters")
        with self.assertRaisesRegex(ValueError, "unique"):
            wrappers.resolve(index, "lambda", "other")

    def test_alternatives_keep_their_own_states_and_evidence(self):
        rules = wrappers.bodies(native_model.link.RATTLE)
        children = rules["parse_maybe_star_pattern"][1]
        facts = wrappers.evidence(children, wrappers.limits(rules), native_model.choice_evidence)
        self.assertNotIn("parse_pattern.ensures", facts["-in-Some"])
        self.assertIn("known.borrow-parse_star_pattern.new", facts[""])
        self.assertIn("known.parse_star_pattern-found.ensures.model", facts[""])
        self.assertIn("known.parse_pattern.ensures.ordered", facts[""])
        self.assertNotIn("absurd", facts[""])

    def test_names_and_equations_come_from_the_export(self):
        rules = {"parse_a": ("outer", ["parse_b", "parse_c"]), "parse_b": ("inner", ["parse_star_pattern"])}
        index = {
            "outer.parse_a": ("F", "a", False), "outer.parse_a.eq_def": ("P", "a-eq", False),
            "inner.parse_b": ("G", "parse-b", True), "outer.parse_c": ("F", "c", True),
            "pattern.parse_star_pattern": ("H", "star", True),
        }
        code = wrappers.render(rules, index, wrappers.limits(rules))
        self.assertIn("depth (alt source1.parse-b (leaf source0.c))", code)
        self.assertIn("source2.a-eq src s p d k", code)
        self.assertIn("prove source1.parse-b parse_b-plan refl", code)
        self.assertIn("d ≤ 0 → Exact source0.a", code)
        self.assertIn("parse_b xs old new i d r = Exact source1.parse-b", code)
