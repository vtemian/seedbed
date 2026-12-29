import ast
import re
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import builds
import proof_size
import workloads
from bench_rattle import Timing

RUST, RATTLE = Path("rust"), Path("rattle")
TIMES = {RUST: Timing([1, 2, 1, 4], 9), RATTLE: Timing([2, 2, 1, 5], 9)}


class Builds(unittest.TestCase):
    def test_python_proof_sizes_exclude_other_languages(self):
        for folder, group in (("Spec", "specification"), ("Proofs", "proofs")):
            pattern = proof_size.GROUPS["Rust"][group]
            paths = [f"lean/{folder}/{name}.lean" for name in (
                "RustName", "Parser/Rust", "PHPName", "Parser/PHP",
                "PHP", "PHP/Input", "Rust", "Rust/Input", "TypeScript", "TypeScript/Input",
            )]
            self.assertEqual([path for path in paths if re.fullmatch(pattern, path)], paths[:4])

    def test_workloads_are_valid_and_large_enough(self):
        for name, snippet in workloads.SNIPPETS.items():
            with self.subTest(name=name):
                ast.parse(snippet * 2)
                self.assertGreaterEqual(len(workloads.source(snippet).encode()), workloads.SIZE)

    def test_python_proof_size_ignores_css_and_typescript(self):
        for group, folder in (("specification", "Spec"), ("proofs", "Proofs")):
            pattern = proof_size.GROUPS["Rust"][group]
            for name in ("CSS", "TypeScript"):
                self.assertIsNone(re.fullmatch(pattern, f"lean/{folder}/{name}.lean"))
                self.assertIsNone(re.fullmatch(pattern, f"lean/{folder}/{name}/Input.lean"))
            for name in ("CSSName", "Lexical/Input"):
                self.assertIsNotNone(re.fullmatch(pattern, f"lean/{folder}/{name}.lean"))

    def test_proof_generators_cover_contract_and_measure_scripts(self):
        pattern = proof_size.GROUPS["Rattle"]["proof generators"]
        paths = [f"tools/{name}.py" for name in ("native_a", "port_a", "link_a", "gen_parser_sizes", "gen_rattle")]
        self.assertEqual([path for path in paths if re.fullmatch(pattern, path)], paths[:-1])

    def test_library_skips_installed_packages(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "site-packages").mkdir()
            (root / "site-packages/a.py").touch()
            with self.assertRaisesRegex(SystemExit, "no Python files"):
                builds.library(root)
            (root / "b.py").touch()
            self.assertEqual(builds.library(root), [root / "b.py"])

    def test_each_corpus_runs_on_each_cpu(self):
        with (
            patch.object(builds.os, "sched_setaffinity", create=True) as pin,
            patch.object(builds, "measure", return_value=(1, 8000, 3, TIMES)),
        ):
            rows = builds.compare({"library": [RUST, RATTLE], "names": [RUST]}, RUST, RATTLE, [2, 4])
        self.assertEqual([call.args for call in pin.call_args_list], [(0, {2}), (0, {4})] * 2)
        self.assertEqual([row["corpus"] for row in rows], ["library", "library", "names", "names"])
        self.assertEqual(builds.table(rows[:1]).splitlines()[1].split(),
                         ["library", "2", "2.0", "1.6", "2.000", "1.000", "1.000", "1.250"])

    def test_refused_workload_fails(self):
        with (
            patch.object(builds.os, "sched_setaffinity", create=True),
            patch.object(builds, "measure", return_value=(0, 1, 1, TIMES)),
            self.assertRaisesRegex(SystemExit, "refused"),
        ):
            builds.compare({"names": [RUST]}, RUST, RATTLE, [2])
