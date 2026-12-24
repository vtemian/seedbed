import re
import unittest

import gen_parser_frames as frames


class ParserFrames(unittest.TestCase):
    def test_existing_clauses_and_tests_survive(self):
        body = """fn grow(state: &mut Parser)
    ensures { state.new ≡ record state.old { memo = state.old.memo } }
    total_if { ⊤ }
{
    loop {
        let found = step(state);
        if found { return; }
    }
}

#[cfg(test)]
mod tests { fn fake(state: &mut Parser) {} }
"""
        output, count, loops = frames.annotate("parser/file", body)
        self.assertEqual(count, 1)
        self.assertEqual(loops, {"parser-file-grow": "found"})
        self.assertEqual(output.count(frames.CLAUSE), 1)
        self.assertEqual(output.count(frames.GUARD), 1)
        self.assertEqual(output.replace(f"    {frames.CLAUSE}\n    {frames.GUARD}\n", ""), body)
        self.assertEqual(frames.annotate("parser/file", output), (output, count, loops))

    def test_preserve_manual_panic_conditions_and_total_functions(self):
        body = f"""fn remember(state: &mut Parser)
    {frames.CLAUSE}
    total_if {{ ⊤ }}
    panics_only_if {{ ¬ (specs.ValidMemo state.old) × (state.old.tokens ≡ []) }}
{{}}
#[total]
fn finish_total_if_ready(state: &mut Parser)
    {frames.CLAUSE}
{{}}
"""
        self.assertEqual(frames.annotate("parser/file", body), (body, 2, {}))

    def test_only_mutable_parser_arguments_receive_clauses(self):
        body = """fn at(state: &Parser) -> bool { true }
fn add(value: &mut Vec<Parser>) {}
impl Rule {
    pub(super) fn parse(self, state: &mut Parser) {
        while index < 3 { index += 1; }
    }
}
"""
        output, count, loops = frames.annotate("parser/file", body)
        self.assertEqual(count, 1)
        self.assertEqual(loops, {"parser-file-parse": "index"})
        self.assertIn("state: &mut Parser)\n        " + frames.CLAUSE + "\n    {", output)

    def test_unsupported_shapes_are_reported(self):
        for src in (
            "fn f(s: &mut Parser) {}",
            f"fn f(state: &mut Parser)\n    {frames.CLAUSE}\n    {frames.CLAUSE}\n{{}}",
            "fn f(state: &mut Parser) { loop {} loop {} }",
            "fn f(state: &mut Parser) { while ready() {} }",
        ):
            with self.subTest(src=src), self.assertRaises(ValueError):
                frames.annotate("parser/file", src)

    def test_every_parser_mutator_has_one_clause_and_keeps_its_code(self):
        outputs, count, loops = frames.generate(frames.ROOT)
        seen = 0
        for path, body in outputs.items():
            if path.suffix != ".rt":
                continue
            module = path.relative_to(frames.ROOT / "src").with_suffix("").as_posix()
            source = body.partition(frames.runtime.TESTS)[0]
            expected = len(re.findall(r"&\s*mut\s+Parser\b", source))
            self.assertEqual(source.count(frames.CLAUSE), expected, module)
            tokens = [word for word, _, _ in frames.runtime.tokens(source)]
            self.assertEqual(tokens.count("panics_only_if"), tokens.count("total_if"), module)
            self.assertEqual(frames.annotate(module, body)[0], body)
            seen += expected
        self.assertEqual(count, seen)
        self.assertIn("parser-grow", loops)
        self.assertEqual(loops["parser-statement-repeat_statement"], "state")
        for name, loop in loops.items():
            declaration = frames.invariant(name, loop).removesuffix("}\n")
            self.assertIn(declaration, outputs[frames.ROOT / "proofs/Invariants.antt"])
