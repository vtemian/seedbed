from __future__ import annotations

import unittest
from pathlib import Path

from tools.typescript.coverage import STAGES, Snapshot, baseline, check

NAME = "primary_expression.name"
JSX = "primary_expression.jsx"


def fixture(progress: int = 0) -> tuple[Snapshot, dict[str, set[str]]]:
    modes = {NAME: {"ts", "tsx"}, JSX: {"tsx"}}
    sources = {"ts_identifier_expression": NAME, "tsx_jsx_expression": JSX}
    done = {stage: {NAME} if index < progress else set() for index, stage in enumerate(STAGES)}
    pending = {stage: sorted(modes.keys() - covered) for stage, covered in done.items()}
    return Snapshot(modes, sources, pending), done


class CoverageTests(unittest.TestCase):
    def test_sibling_alternatives_advance_independently(self) -> None:
        for progress in range(len(STAGES) + 1):
            current, done = fixture(progress)
            self.assertEqual(check(current, done), [])

    def test_completed_inventory_has_empty_lists(self) -> None:
        current, done = fixture(len(STAGES))
        for stage in STAGES:
            current.pending[stage].clear()
            done[stage].add(JSX)
        self.assertEqual(check(current, done), [])

    def test_each_pending_list_matches_exactly(self) -> None:
        for stage in STAGES:
            current, done = fixture()
            del current.pending[stage]
            self.assertTrue(check(current, done))
            for entries in [[JSX, JSX], [], [JSX, NAME], [JSX, "unknown.choice"]]:
                with self.subTest(stage=stage, entries=entries):
                    current, done = fixture(len(STAGES))
                    current.pending[stage] = entries
                    self.assertTrue(check(current, done))

    def test_completion_requires_earlier_stages(self) -> None:
        for stage in STAGES[1:]:
            with self.subTest(stage=stage):
                current, done = fixture()
                current.pending[stage].remove(NAME)
                done[stage].add(NAME)
                self.assertTrue(check(current, done))

    def test_previously_completed_stage_cannot_regress(self) -> None:
        for index, stage in enumerate(STAGES):
            with self.subTest(stage=stage):
                prior, _ = fixture(index + 1)
                current, done = fixture(index)
                self.assertIn(NAME, "\n".join(check(current, done, prior)))

    def test_removal_even_when_every_ledger_agrees(self) -> None:
        prior, _ = fixture()
        current, done = fixture()
        del current.modes[JSX]
        del current.sources["tsx_jsx_expression"]
        for entries in current.pending.values():
            entries.remove(JSX)
        self.assertEqual(check(current, done), [])
        self.assertEqual(check(prior, done, current), [])
        self.assertIn(JSX, "\n".join(check(current, done, prior)))

    def test_lost_mode_or_source(self) -> None:
        prior, _ = fixture()
        current, done = fixture()
        current.modes[NAME].remove("tsx")
        self.assertTrue(check(current, done, prior))
        current, done = fixture()
        current.sources["other_identifier"] = current.sources.pop("ts_identifier_expression")
        self.assertTrue(check(current, done, prior))

    def test_reads_committed_inventory(self) -> None:
        prior = baseline(Path(__file__).resolve().parents[2])
        self.assertIsNotNone(prior)
        self.assertEqual(prior.sources["tsx_jsx_expression"], JSX)
        self.assertEqual(prior.modes[JSX], {"tsx"})
