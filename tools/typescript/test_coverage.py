from __future__ import annotations

import unittest
from pathlib import Path

from tools.typescript.coverage import (
    STAGES, Snapshot, baseline, certified, check, completed, implemented, javascript_entries,
    rust_functions, snapshot,
)

NAME = "primary_expression.name"
JSX = "primary_expression.jsx"
PRIMARY = "seedbed_typescript.parser.primary.parse_primary_expression"


class ImplementationTests(unittest.TestCase):
    header = "id\tfunction\n"
    row = f"{NAME}\t{PRIMARY}\n"

    def test_only_top_level_rule_bodies_count(self) -> None:
        files = {
            "parser/primary.rs": (
                "pub(crate) fn parse_primary_expression(\n    pos: usize,\n) -> usize {\n"
                "    fn parse_nested() { return; }\n    pos\n}\n"
                "// fn parse_line_comment() { return; }\n"
                "/*\nfn parse_block_comment() { return; }\n*/\n"
                'const SAMPLE: &str = "\nfn parse_string() { return; }\n";\n'
                'const RAW: &str = r#"\nfn parse_raw() { return; }\n"#;\n'
                "trait Grammar {\n    fn parse_signature();\n}\n"
                "#[test]\nfn parse_standalone() { return; }\n"
                "#[cfg(test)]\nfn parse_test() { return; }\nfn parse_empty() {}\n"
            ),
            "parser/dispatch.rs": "pub fn parse_dispatch() { return; }\n",
            "scanner.rs": "pub fn scan_name() -> bool { true }\nfn parse_type() { return; }\n",
            "check.rs": "fn check_labels() -> bool { false }\n",
        }
        self.assertEqual(rust_functions(files), {
            PRIMARY, "seedbed_typescript.scanner.scan_name", "seedbed_typescript.check.check_labels",
        })

    def test_registry_releases_only_named_alternatives(self) -> None:
        registry = self.header + self.row
        self.assertEqual(implemented(registry, {PRIMARY}), {NAME})
        self.assertEqual(implemented(registry + f"{JSX}\t{PRIMARY}\n", {PRIMARY}), {NAME, JSX})

    def test_existing_rule_needs_registration(self) -> None:
        rules = {"primary_expression", "type"}
        helper = "seedbed_typescript.parser.parse_helper"
        registry = self.header + self.row
        self.assertEqual(implemented(registry, {PRIMARY, helper}, rules), {NAME})
        with self.assertRaisesRegex(ValueError, "Unregistered Rust function"):
            implemented(registry, {PRIMARY, "seedbed_typescript.parser.types.parse_type"}, rules)

    def test_javascript_file_needs_its_own_function_proof_and_witness(self) -> None:
        js = "seedbed_typescript.parser.full.javascript.source.parse_source_file"
        ts = "seedbed_typescript.parser.full.source_file.parse_source_file"
        row = (
            "-\tseedbed_typescript.parser.full.javascript.source.javascript_parse_source_file_spec\t"
            "Proofs.TypeScript.JavaScript.File\tseedbed_typescript.coverage.javascript_parse_source_file"
        )
        entries = {ts, js}
        proofs = frozenset({row})
        actual = javascript_entries(entries, proofs)
        self.assertEqual(actual, {js})
        with self.assertRaisesRegex(ValueError, "Missing JavaScript function"):
            javascript_entries({ts}, proofs)
        with self.assertRaisesRegex(ValueError, "Unregistered JavaScript function"):
            javascript_entries(entries | {js.replace(".source.", ".other.")}, proofs)
        for bad in ["", row.replace(".source.", ".other."), row.replace(".File", ".Other"),
                    row.replace("coverage.javascript_", "coverage."), row.replace("-", "source_file")]:
            with self.subTest(row=bad), self.assertRaisesRegex(ValueError, "Missing JavaScript proof"):
                javascript_entries(entries, frozenset({bad}))
        registry = self.header + f"source_file.single\t{ts}\n"
        self.assertEqual(implemented(registry, entries - actual, {"source_file"}), {"source_file.single"})
        with self.assertRaisesRegex(ValueError, "Missing Rust function"):
            implemented(registry.replace(ts, js), entries - actual, {"source_file"})

    def test_a_combined_check_covers_its_group(self) -> None:
        inner = "seedbed_typescript.check.labels.check_label_check"
        outer = "seedbed_typescript.check.labels.check_labels"
        registry = self.header + f"label_check.name\t{outer}\n"
        self.assertEqual(implemented(registry, {inner, outer}, {"label_check"}), {"label_check.name"})
        stray = inner.replace(".labels.", ".other.")
        with self.assertRaisesRegex(ValueError, "Unregistered Rust function"):
            implemented(registry, {inner, outer, stray}, {"label_check"})
        with self.assertRaisesRegex(ValueError, "Mismatched function"):
            implemented(registry.replace("check_labels", "check_other"), {outer})

    def test_regex_rules_share_one_function(self) -> None:
        shared = "seedbed_typescript.check.regex.check_regex"
        rows = f"regex_flag.unknown\t{shared}\nregex_group.name\t{shared}\n"
        self.assertEqual(implemented(self.header + rows, {shared}, {"regex_flag", "regex_group"}),
                         {"regex_flag.unknown", "regex_group.name"})
        with self.assertRaisesRegex(ValueError, "Mismatched function"):
            implemented(self.header + f"label_check.name\t{shared}\n", {shared})

    def test_invalid_registry_data(self) -> None:
        wrong_name = PRIMARY.replace("parse_primary_expression", "parse_expression")
        wrong_module = PRIMARY.replace(".parser.", ".scanner.")
        other = PRIMARY.replace(".primary.", ".other.")
        for invalid in [
            "", "rule\tfunction\n" + self.row, self.header + self.row * 2,
            self.header + self.row.rstrip() + "\textra\n", self.header + f"{NAME}\n",
            self.header + f"primary_expression\t{PRIMARY}\n",
            self.header + f"{NAME}\t{wrong_name}\n", self.header + f"{NAME}\t{wrong_module}\n",
            self.header + self.row + f"{JSX}\t{other}\n",
        ]:
            with self.subTest(data=invalid), self.assertRaises(ValueError):
                implemented(invalid, {PRIMARY, wrong_name, wrong_module, other})
        with self.assertRaises(ValueError):
            implemented(self.header + self.row, {other})


class CertificateTests(unittest.TestCase):
    rule = "line_terminator_sequence"
    header = "rule\tproof\tmodule\twitness\n"
    helper = (
        "-\tseedbed_typescript.source.read_byte_spec\tProofs.TypeScript.Source\t"
        "seedbed_typescript.coverage.read_byte\n"
    )
    row = (
        f"{rule}\tseedbed_typescript.scanner.scan_{rule}_spec\t"
        f"Proofs.TypeScript.Lexical.Line\tseedbed_typescript.coverage.scan_{rule}\n"
    )

    def test_only_exact_rule_releases_its_alternatives(self) -> None:
        expected = {f"{self.rule}.lf", f"{self.rule}.crlf"}
        modes = {key: {"ts", "tsx"} for key in expected | {f"{self.rule}_extra.lf", "read_byte.byte"}}
        self.assertEqual(certified(modes, self.header + self.helper), set())
        self.assertEqual(certified(modes, self.header + self.helper + self.row), expected)

    def test_exact_alternative_scopes(self) -> None:
        lf, cr = f"{self.rule}.lf", f"{self.rule}.cr"
        modes = {key: {"ts", "tsx"} for key in [lf, cr, f"{self.rule}.crlf", NAME]}
        ledger = self.header + self.row
        self.assertEqual(certified(modes, ledger.replace(self.rule, lf, 1)), {lf})
        self.assertEqual(certified(modes, ledger.replace(self.rule, f"{cr},{lf}", 1)), {lf, cr})
        for scope in [f"{lf},{lf}", f"{lf},{NAME}", f"{lf},", f"{self.rule}.bad", f"{lf},{self.rule}"]:
            with self.subTest(scope=scope), self.assertRaises(ValueError):
                certified(modes, ledger.replace(self.rule, scope, 1))
        other = self.row.replace(self.rule, lf, 1).replace("scan_", "parse_")
        with self.assertRaisesRegex(ValueError, "duplicate rule"):
            certified(modes, ledger + other)

    def test_rejects_duplicate_or_mismatched_certificates(self) -> None:
        for invalid, reason in [
            (self.helper.replace("coverage.read_byte", "coverage.other"), "Duplicate"),
            (self.helper.replace(".source.", ".other."), "Duplicate"),
            (self.row.replace(self.rule, "unknown"), "Unknown"),
            (self.row.replace(f"scan_{self.rule}", "scan_other"), "Mismatched function"),
            (self.row.replace(f"coverage.scan_{self.rule}", "coverage.scan_other"), "Unexpected witness"),
        ]:
            with self.subTest(row=invalid), self.assertRaisesRegex(ValueError, reason):
                certified({f"{self.rule}.lf": {"ts", "tsx"}}, self.header + self.helper + invalid)


class RecursiveLedgerTests(unittest.TestCase):
    child = "primary_expression.class"
    initial = "primary_expression.integer"
    full = f"full/{NAME}"
    parser = "seedbed_typescript.parser.recursive.parse_primary_expression"
    stages = {
        NAME: frozenset({"initial", "full"}),
        child: frozenset({"full"}),
        initial: frozenset({"initial"}),
    }

    def certificates(self, scope: str) -> set[str]:
        modes = {key: {"ts", "tsx"} for key in self.stages}
        ledger = (
            CertificateTests.header
            + f"{NAME},{self.initial}\t{PRIMARY}_spec\tProofs.TypeScript.Parser.Primary\t"
            "seedbed_typescript.coverage.parse_primary_expression\n"
            + f"{scope}\t{self.parser}_spec\tProofs.TypeScript.Parser.DriverEntries\t"
            "seedbed_typescript.coverage.recursive.parse_primary_expression\n"
        )
        return certified(modes, ledger, parser_stages=self.stages)

    def implementations(self, full: str, function: str) -> set[str]:
        rows = [(NAME, PRIMARY), (self.initial, PRIMARY), (self.child, self.parser), (full, function)]
        ledger = ImplementationTests.header + "".join(f"{key}\t{fn}\n" for key, fn in rows)
        return implemented(ledger, {PRIMARY, self.parser, function}, {"primary_expression"},
                           parser_stages=self.stages)

    def test_exact_bodies_with_and_without_shared_alternatives(self) -> None:
        expected = {*self.stages, self.full}
        self.assertEqual(self.certificates(f"{self.full},{self.child}"), expected)
        self.assertEqual(self.implementations(self.full, self.parser), expected)
        registry = f"{self.child}\t{self.parser}\n{self.initial}\t{PRIMARY}\n"
        self.assertEqual(implemented(ImplementationTests.header + registry,
                                     {PRIMARY, self.parser}, {"primary_expression"},
                                     parser_stages=self.stages), {self.initial, self.child})

    def test_wrong_stage_or_mixed_scope(self) -> None:
        for scope in [NAME, self.initial, f"full/{self.child}", f"full/{self.initial}",
                      "primary_expression", f"{self.full},{NAME}", f"{self.full},{self.full}"]:
            with self.subTest(scope=scope), self.assertRaises(ValueError):
                self.certificates(scope)
        for key, function in [(self.full, PRIMARY), (f"full/{self.child}", self.parser),
                              (f"full/{self.initial}", self.parser), (NAME, self.parser)]:
            with self.subTest(key=key, function=function), self.assertRaises(ValueError):
                self.implementations(key, function)

    def test_disjoint_initial_and_full_scopes(self) -> None:
        modes = {"type.number": {"ts"}, "type.conditional": {"ts"}}
        stages = {"type.number": frozenset({"initial"}), "type.conditional": frozenset({"full"})}
        initial = "seedbed_typescript.parser.types.parse_type"
        recursive = "seedbed_typescript.parser.recursive.parse_type"
        proof = (f"type.number\t{initial}_spec\tProofs.TypeScript.Parser.Types\t"
                 "seedbed_typescript.coverage.parse_type\n")
        late = (f"type.conditional\t{recursive}_spec\tProofs.TypeScript.Parser.DriverEntries\t"
                "seedbed_typescript.coverage.recursive.parse_type\n")
        header = CertificateTests.header
        self.assertEqual(certified(modes, header + proof + late, parser_stages=stages), set(modes))
        invalid = [
            late.replace("type.conditional", "full/type.conditional"),
            late.replace("type.conditional", "type"),
            late.replace("type.conditional", "-"),
            late.replace(".DriverEntries", ".Types"),
            late.replace("coverage.recursive.", "coverage."),
            late.replace(".recursive.parse_type_spec", ".recursive.parse_other_spec"),
            proof.replace(".Types", ".DriverEntries"),
            proof.replace("type.number", "type.conditional"),
        ]
        for row in invalid:
            with self.subTest(row=row), self.assertRaises(ValueError):
                certified(modes, header + row, parser_stages=stages)
        registry = ImplementationTests.header + f"type.number\t{initial}\ntype.conditional\t{recursive}\n"
        self.assertEqual(implemented(registry, {initial, recursive}, {"type"},
                                     parser_stages=stages), set(modes))
        with self.assertRaisesRegex(ValueError, "Unregistered Rust function"):
            implemented(registry, {initial, recursive, "seedbed_typescript.parser.extra.parse_type"},
                        {"type"}, parser_stages=stages)

    def test_proof_and_implementation_must_name_the_same_function(self) -> None:
        leaf = "seedbed_typescript.parser.primary.parse_binding_identifier"
        row = (f"binding_identifier\t{leaf}_spec\tProofs.TypeScript.Parser.FullNames\t"
               "seedbed_typescript.coverage.parse_binding_identifier\n")
        files = {
            "manifest.tsv": "id\tmodes\towner\tbody\tedges\nbinding_identifier.name\tts\t22\tfull\t-\n",
            "sources.tsv": "source\tid\n",
            "theorems.txt": CertificateTests.header + CertificateTests.helper + row,
            "implementations.tsv": ImplementationTests.header + f"binding_identifier.name\t{leaf}\n",
        }
        self.assertEqual(len(snapshot(files).theorems), 2)
        files["implementations.tsv"] = files["implementations.tsv"].replace(".primary.", ".other.")
        with self.assertRaisesRegex(ValueError, "No matching implementation"):
            snapshot(files)

    def test_retains_early_and_late_evidence_separately(self) -> None:
        modes = {NAME: {"ts", "tsx"}}
        row = (f"{NAME}\t{self.parser}_spec\tProofs.TypeScript.Parser.DriverEntries\t"
               "seedbed_typescript.coverage.recursive.parse_primary_expression")
        previous = Snapshot(modes, {}, {}, frozenset({row}),
                            parser_stages={NAME: frozenset({"full"})})
        current = Snapshot(modes, {}, {stage: [] for stage in STAGES},
                           frozenset({"full/" + row}), parser_stages={NAME: self.stages[NAME]})
        done = {"spec": {NAME}, "functions": {NAME, self.full}, "proofs": {NAME, self.full}}
        self.assertEqual(check(current, done, previous), [])
        current.theorems = frozenset({row.replace(".recursive.", ".primary.")})
        self.assertEqual(check(current, done, previous), [f"Lost required theorem {row}"])


class ManifestTests(unittest.TestCase):
    line = "line_terminator_sequence.lf"
    ledger = CertificateTests.header + CertificateTests.row
    files = {
        "manifest.tsv": (
            "id\tmodes\towner\tbody\tedges\n"
            f"{line}\tts,tsx\t7\tlexical\t-\n"
            f"{JSX}\ttsx\t61\tpending\t-\n"
            f"{NAME}\tts,tsx\t22\tinitial\tnormal.identifier\n"
        ),
        "sources.tsv": "source\tid\n",
        "theorems.txt": ledger,
        "pending_spec.txt": f"{JSX}\n",
        "pending_functions.txt": f"{JSX}\n{NAME}\n",
        "pending_proofs.txt": f"{JSX}\n{NAME}\n",
    }

    def parser_snapshot(self, status: str, proof: str = "") -> Snapshot:
        files = {**self.files, "theorems.txt": self.ledger + proof}
        files["manifest.tsv"] = files["manifest.tsv"].replace("initial", status)
        if status == "shared":
            files["manifest.tsv"] = files["manifest.tsv"].replace(
                "normal.identifier", "normal.identifier|normal.identifier"
            )
            for stage in ("functions", "proofs"):
                files[f"pending_{stage}.txt"] += f"full/{NAME}\n"
        return snapshot(files)

    def test_only_specification_advances_for_parser_bodies(self) -> None:
        for status in ("initial", "full", "shared"):
            with self.subTest(status=status):
                current = self.parser_snapshot(status)
                done = completed(current, self.ledger, {self.line})
                self.assertEqual(current.specified[NAME], "parser")
                self.assertEqual(done["spec"], {self.line, NAME})
                self.assertEqual(done["functions"], {self.line})
                self.assertEqual(done["proofs"], {self.line})
                self.assertEqual(check(current, done), [])

    def test_initial_certificate_and_function_leave_shared_full_body_pending(self) -> None:
        proof = (
            f"{NAME}\t{PRIMARY}_spec\tProofs.TypeScript.Parser.Primary\t"
            "seedbed_typescript.coverage.parse_primary_expression\n"
        )
        prior = self.parser_snapshot("initial", proof)
        current = self.parser_snapshot("shared", proof)
        registry = ImplementationTests.header + ImplementationTests.row
        functions = implemented(registry, {PRIMARY}, specified=current.specified)
        for stage in ("functions", "proofs"):
            prior.pending[stage].remove(NAME)
            current.pending[stage].remove(NAME)
        done = completed(current, self.ledger + proof, functions | {self.line})
        self.assertEqual(done, {stage: {self.line, NAME} for stage in STAGES})
        self.assertEqual(check(prior, done), [])
        self.assertEqual(check(current, done, prior), [])
        for stage in ("functions", "proofs"):
            current.pending[stage].remove(f"full/{NAME}")
            self.assertEqual(check(current, done, prior), [f"Missing pending {stage} entry full/{NAME}"])
            current.pending[stage].append(f"full/{NAME}")
        current.pending["spec"].append(f"full/{NAME}")
        self.assertEqual(check(current, done, prior), [f"Unknown or completed spec entry full/{NAME}"])

    def test_sharing_cannot_reopen_initial_function(self) -> None:
        prior = self.parser_snapshot("initial")
        prior.pending["functions"].remove(NAME)
        current = self.parser_snapshot("shared")
        done = completed(current, self.ledger, {self.line})
        self.assertEqual(check(current, done, prior), [f"Reopened functions entry {NAME}"])

    def test_sharing_keeps_existing_full_work_under_its_qualified_id(self) -> None:
        for before in ("full", "shared"):
            prior = self.parser_snapshot(before)
            current = self.parser_snapshot("shared")
            done = completed(current, self.ledger, {self.line})
            for stage in ("functions", "proofs"):
                prior.pending[stage].remove(NAME if before == "full" else f"full/{NAME}")
            self.assertEqual(check(current, done, prior), [
                f"Reopened functions entry full/{NAME}", f"Reopened proofs entry full/{NAME}",
            ])
            for stage in ("functions", "proofs"):
                current.pending[stage].remove(f"full/{NAME}")
                done[stage].add(f"full/{NAME}")
            self.assertEqual(check(current, done, prior), [])

    def test_qualified_entries_are_exclusive_to_shared_bodies(self) -> None:
        for status in ("initial", "full", "shared"):
            current = self.parser_snapshot(status)
            current.pending["functions"].append(f"full/{NAME}")
            done = completed(current, self.ledger, {self.line})
            reason = "Duplicate pending" if status == "shared" else "Unknown or completed"
            self.assertEqual(check(current, done), [f"{reason} functions entry full/{NAME}"])

    def test_parser_stages_can_grow_without_losing_existing_bodies(self) -> None:
        for before, after, lost in [
            ("initial", "shared", []), ("full", "shared", []), ("shared", "shared", []),
            ("initial", "full", ["initial"]), ("full", "initial", ["full"]),
            ("shared", "initial", ["full"]), ("shared", "full", ["initial"]),
            ("shared", "lexical", ["full", "initial"]), ("full", "check", ["full"]),
        ]:
            with self.subTest(before=before, after=after):
                prior = self.parser_snapshot(before)
                current = self.parser_snapshot(after)
                done = completed(current, self.ledger, {self.line})
                expected = [f"Lost {stage} parser body for {NAME}" for stage in lost]
                self.assertEqual(check(current, done, prior), expected)

    def test_sibling_cannot_replace_a_full_body(self) -> None:
        prior = self.parser_snapshot("shared")
        manifest = self.files["manifest.tsv"].replace("pending\t-", "full\tjsxTag.identifier")
        current = snapshot({**self.files, "manifest.tsv": manifest, "pending_spec.txt": ""})
        done = completed(current, self.ledger, {self.line})
        self.assertEqual(check(current, done), [])
        self.assertEqual(check(current, done, prior), [f"Lost full parser body for {NAME}"])

    def test_reopening_shared_body_loses_both_parser_stages(self) -> None:
        prior = self.parser_snapshot("shared")
        current = self.parser_snapshot("pending")
        current.pending["spec"].append(NAME)
        done = completed(current, self.ledger, {self.line})
        self.assertEqual(check(current, done, prior), [
            f"Reopened spec entry {NAME}", f"Lost full parser body for {NAME}",
            f"Lost initial parser body for {NAME}",
        ])

    def test_check_stages_advance_independently(self) -> None:
        key = "duplicate_jsx_attribute.repeated_name"
        function = "seedbed_typescript.check.check_duplicate_jsx_attribute"
        current = snapshot({
            **self.files, "manifest.tsv": self.files["manifest.tsv"] + f"{key}\ttsx\t70\tcheck\t-\n",
        })
        for stage in ("functions", "proofs"):
            current.pending[stage].append(key)
        done = completed(current, self.ledger, {self.line})
        self.assertIn(key, done["spec"])
        self.assertEqual(check(current, done), [])
        registry = f"id\tfunction\n{key}\t{function}\n"
        functions = implemented(registry, {function}, specified=current.specified)
        current.pending["functions"].remove(key)
        self.assertEqual(check(current, completed(current, self.ledger, functions | {self.line})), [])
        proof = f"duplicate_jsx_attribute\t{function}_spec\tProofs.TypeScript.Check\t"
        ledger = self.ledger + proof + "seedbed_typescript.coverage.check_duplicate_jsx_attribute\n"
        current.pending["proofs"].remove(key)
        self.assertEqual(check(current, completed(current, ledger, functions | {self.line})), [])

    def test_file_body_uses_unqualified_parser_obligations(self) -> None:
        key = "reference_directive.path"
        function = "seedbed_typescript.parser.directives.parse_reference_directive"
        current = snapshot({
            **self.files, "manifest.tsv": self.files["manifest.tsv"] + f"{key}\tts,tsx\t59\tfile\t-\n",
        })
        self.assertEqual(current.specified[key], "parser")
        self.assertNotIn(key, current.parser_stages)
        done = completed(current, self.ledger, {self.line})
        for stage in ("functions", "proofs"):
            current.pending[stage].append(key)
        self.assertEqual(check(current, done), [])
        for stage in ("functions", "proofs"):
            current.pending[stage].append(f"full/{key}")
            self.assertEqual(check(current, done), [f"Unknown or completed {stage} entry full/{key}"])
            current.pending[stage].pop()
        for stage in ("functions", "proofs"):
            current.pending[stage].remove(key)
        registry = f"id\tfunction\n{key}\t{function}\n"
        functions = implemented(registry, {function}, specified=current.specified)
        proof = f"reference_directive\t{function}_spec\tProofs.TypeScript.Parser.Directives\t"
        ledger = self.ledger + proof + "seedbed_typescript.coverage.parse_reference_directive\n"
        self.assertEqual(check(current, completed(current, ledger, functions | {self.line})), [])

    def test_wrong_phase_cannot_claim_implementation_or_proof(self) -> None:
        for body, module, prefix in [
            ("check", "parser", "parse"), ("check", "scanner", "scan"),
            ("initial", "check", "check"), ("lexical", "check", "check"),
            ("full", "scanner", "scan"), ("shared", "check", "check"),
            ("file", "scanner", "scan"), ("file", "check", "check"),
        ]:
            manifest = f"id\tmodes\towner\tbody\tedges\nlabels.name\ttsx\t70\t{body}\t-\n"
            files = {"manifest.tsv": manifest, "sources.tsv": "source\tid\n"}
            function = f"seedbed_typescript.{module}.{prefix}_labels"
            registry = f"id\tfunction\nlabels.name\t{function}\n"
            proof = f"labels\t{function}_spec\tProofs.TypeScript.Labels\t"
            proof += f"seedbed_typescript.coverage.{prefix}_labels\n"
            with self.subTest(body=body, module=module), self.assertRaisesRegex(ValueError, "Wrong phase"):
                implemented(registry, {function}, specified=snapshot(files).specified)
            with self.subTest(body=body, module=module), self.assertRaisesRegex(ValueError, "Wrong phase"):
                snapshot({**files, "theorems.txt": CertificateTests.header + proof})

    def test_new_sibling_stays_pending(self) -> None:
        prior = snapshot({
            name: "".join(row for row in text.splitlines(keepends=True) if JSX not in row)
            for name, text in self.files.items()
        })
        current = snapshot(self.files)
        done = completed(current, self.ledger, {self.line})
        self.assertEqual(check(current, done, prior), [])
        current.pending["spec"].remove(JSX)
        self.assertIn(f"Missing pending spec entry {JSX}", check(current, done, prior))

    def test_implementation_leaves_proofs_and_sibling_pending(self) -> None:
        current = snapshot(self.files)
        current.pending["functions"].remove(NAME)
        done = completed(current, self.ledger, {self.line, NAME})
        self.assertEqual(done["proofs"], {self.line})
        self.assertEqual(check(current, done), [])
        current.pending["functions"].remove(JSX)
        self.assertIn(f"Missing pending functions entry {JSX}", check(current, done))

    def test_helper_can_become_a_rule_with_the_same_certificate(self) -> None:
        rule = CertificateTests.rule
        helper = self.ledger.replace(rule, "-", 1)
        prior = snapshot({
            **self.files, "theorems.txt": helper,
            "pending_proofs.txt": self.files["pending_proofs.txt"] + self.line + "\n",
        })
        before = completed(prior, helper, {self.line})
        self.assertEqual(before["proofs"], set())
        self.assertEqual(check(prior, before), [])
        for scope in (self.line, rule):
            ledger = self.ledger.replace(rule, scope, 1)
            current = snapshot({**self.files, "theorems.txt": ledger})
            done = completed(current, ledger, {self.line})
            self.assertEqual(done["proofs"], {self.line})
            self.assertEqual(check(current, done, prior), [])
            self.assertIn(f"Lost required theorem {self.line}\t", "\n".join(check(prior, before, current)))
        for changed in (
            self.ledger.replace(".scanner.", ".scanner.other."),
            self.ledger.replace(".Lexical.Line", ".Lexical.Other"),
        ):
            moved = snapshot({**self.files, "theorems.txt": changed})
            done = completed(moved, changed, {self.line})
            self.assertIn("Lost required theorem -\t", "\n".join(check(moved, done, prior)))

    def test_proof_scope_can_widen_but_not_shrink(self) -> None:
        def scoped(scope: str) -> Snapshot:
            row = f"{scope}\t{PRIMARY}_spec\tProofs.TypeScript.Parser.Primary\t"
            row += "seedbed_typescript.coverage.parse_primary_expression\n"
            return snapshot({**self.files, "theorems.txt": self.ledger + CertificateTests.helper + row})

        narrow = scoped(NAME)
        wide = scoped(f"{JSX},{NAME}")
        whole = scoped("primary_expression")
        done = completed(narrow, self.ledger, {self.line})
        self.assertIn(CertificateTests.helper.rstrip(), narrow.theorems)
        self.assertEqual(check(wide, done, narrow), [])
        self.assertEqual(check(whole, done, narrow), [])
        self.assertEqual(whole.theorems, wide.theorems)
        self.assertIn(f"Lost required theorem {JSX}\t", "\n".join(check(narrow, done, whole)))

    def test_whole_rule_proof_requires_every_implementation(self) -> None:
        current = snapshot(self.files)
        current.pending["functions"].remove(NAME)
        current.pending["proofs"].clear()
        proof = (
            f"primary_expression\t{PRIMARY}_spec\tProofs.TypeScript.Parser.Primary\t"
            "seedbed_typescript.coverage.parse_primary_expression\n"
        )
        done = completed(current, self.ledger + proof, {self.line, NAME})
        self.assertIn(f"proofs has no prerequisite for {JSX}", check(current, done))

    def test_baseline_before_body_column_preserves_released_alternatives(self) -> None:
        old = dict(self.files)
        old["manifest.tsv"] = "".join(
            "\t".join(row.split("\t")[:3]) + "\n" for row in old["manifest.tsv"].splitlines()
        )
        old["pending_spec.txt"] += f"{NAME}\n"
        prior = snapshot(old)
        current = snapshot(self.files)
        done = completed(current, self.ledger, {self.line})
        self.assertEqual(check(current, done, prior), [])
        current.pending["spec"].append(self.line)
        self.assertIn(f"Reopened spec entry {self.line}", check(current, done, prior))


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

    def test_removed_helper_theorem(self) -> None:
        prior, _ = fixture()
        prior.theorems = frozenset({CertificateTests.helper})
        current, done = fixture()
        self.assertIn("read_byte_spec", "\n".join(check(current, done, prior)))
