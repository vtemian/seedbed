from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from tools.typescript.check_choices import choices, generate


class CatalogueTests(unittest.TestCase):
    def setUp(self):
        self.family = {"rule": "example_check", "classifier": "exampleIssue",
                       "block": "examples", "choices": ["second", "first"], "separate": []}
        self.fields = [
            {"label": "second", "role": "elements", "selector": "inner_range", "slot": 3, "many": True},
            {"label": "first", "role": "key", "selector": "child_span", "slot": 0, "many": False},
        ]
        self.model = {
            "entries": [["other", "first"], ["example_check", "first"],
                        ["example_check", "second"], ["tail", "last"]],
            "groups": [self.family],
            "blocks": [["examples", 2], ["endChecks", 1]],
            "plans": [{"rule": "example_check", "tag": "Example", "plan": "examplePlan",
                       "equation": "plan_exact", "arms": self.fields}],
        }

    def test_scoped_priorities_follow_registry_and_probes_follow_plan(self):
        files = generate.sources(self.model)
        rust = files[generate.RUST / "example_check/plan.rs"]
        self.assertLess(rust.index("inner_range(file, node, 3)"), rust.index("child_span(file, node, 0)"))
        self.assertLess(rust.index("priority: 2"), rust.index("priority: 1"))
        spec = files[generate.SPEC / "CheckChoiceExampleCheck.lean"]
        self.assertLess(spec.index('"first"'), spec.index('"second"'))
        self.assertIn("syntaxChecks.drop 1", spec)
        proof = files[generate.PROOF / "FullChoiceExampleCheck.lean"]
        self.assertIn("namespace seedbed_typescript.check.example_check.plan", proof)
        self.assertIn("check.example_check.plan.check_example_check file h", proof)
        self.assertIn("← plan_exact", proof)
        self.assertIn("priority := 2#usize", proof)
        self.assertIn("(g := Full.ChoiceExampleCheck.group) (n := n)", proof)
        self.assertIn("check_stack.earlier best hit", proof)

    def test_contextual_body_is_not_generated(self):
        self.model["plans"] = []
        files = generate.sources(self.model)
        self.assertNotIn(generate.RUST / "example_check.rs", files)
        self.assertNotIn(generate.PROOF / "FullChoiceExampleCheckBody.lean", files)
        self.assertIn("emit_first", files[generate.RUST / "example_check/marks.rs"])
        self.assertIn("check_example_check_using valid", files[generate.PROOF / "FullChoiceExampleCheck.lean"])

    def test_separate_alternatives_leave_the_group(self):
        self.model["plans"] = []
        self.family["separate"] = ["second"]
        groups, _ = choices.load(self.model)
        self.assertEqual(groups["example_check"].rows, (("first", 1),))
        for separate in [["missing"], ["first", "second"]]:
            self.family["separate"] = separate
            with self.subTest(separate=separate), self.assertRaisesRegex(ValueError, "Unknown separate"):
                choices.load(self.model)

    def test_missing_unordered_or_repeated_alternatives(self):
        self.fields.pop()
        with self.assertRaisesRegex(ValueError, "Incomplete plan"):
            choices.load(self.model)
        self.model["plans"] = []
        self.model["entries"][2:2] = [["other", "second"]]
        self.model["blocks"][0][1] = 3
        with self.assertRaisesRegex(ValueError, "Interleaved family"):
            choices.load(self.model)
        self.model["entries"].append(["example_check", "first"])
        with self.assertRaisesRegex(ValueError, "Non-unique"):
            choices.load(self.model)

    def test_slots_and_selectors_are_checked(self):
        for attr, value in [("slot", None), ("slot", -1), ("slot", True), ("slot", 32),
                            ("many", False), ("selector", "wrong"), ("role", "../../")]:
            with self.subTest(attr=attr, value=value), patch.dict(self.fields[0], {attr: value}):
                with self.assertRaises(ValueError):
                    choices.load(self.model)

    def test_failure_on_missing_or_stale_blocks(self):
        for block in ["missing", "endChecks"]:
            self.family["block"] = block
            with self.assertRaises(ValueError):
                choices.load(self.model)


class OutputTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.target = generate.SPEC / "CheckChoiceExampleCheck.lean"
        self.data = {self.target: b"expected\n"}

    def test_check_does_not_restore_edits(self):
        generate.sync(self.root, self.data, True)
        path = self.root / self.target
        path.write_bytes(b"edited\n")
        with self.assertRaisesRegex(ValueError, "Stale"):
            generate.sync(self.root, self.data, False)
        self.assertEqual(path.read_bytes(), b"edited\n")

    def test_write_preserves_handwritten_files_and_refuses_obsolete_modules(self):
        manual = self.root / generate.PROOF / "FullChoiceExampleCheckBody.lean"
        manual.parent.mkdir(parents=True)
        manual.write_bytes(b"manual\n")
        generate.sync(self.root, self.data, True)
        self.assertEqual(manual.read_bytes(), b"manual\n")
        extra = self.root / generate.PROOF / "FullChoiceOldCheck.lean"
        extra.write_bytes(b"stale\n")
        with self.assertRaisesRegex(ValueError, "Obsolete"):
            generate.sync(self.root, self.data, True)
        self.assertTrue(extra.exists())

    def test_write_refuses_links_and_manual_targets(self):
        manual = self.root / generate.SPEC / "CheckChoiceFields.lean"
        manual.parent.mkdir(parents=True)
        manual.write_bytes(b"manual\n")
        with self.assertRaisesRegex(ValueError, "Unexpected"):
            generate.sync(self.root, {manual.relative_to(self.root): b"wrong\n"}, True)
        (self.root / self.target).symlink_to(manual)
        with self.assertRaisesRegex(ValueError, "ordinary"):
            generate.sync(self.root, self.data, True)
        self.assertEqual(manual.read_bytes(), b"manual\n")

    @patch.object(generate, "index_paths")
    def test_index_finds_missing_untracked_and_unstaged_sources(self, names):
        names.return_value = set(self.data)
        with self.assertRaisesRegex(ValueError, "Missing"):
            generate.tracked(self.root, set(), True)
        with self.assertRaisesRegex(ValueError, "differ"):
            generate.tracked(self.root, set(self.data), True)
        names.return_value = set()
        with self.assertRaisesRegex(ValueError, "Untracked"):
            generate.tracked(self.root, set(self.data), False)
