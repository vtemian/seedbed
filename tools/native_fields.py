import link_rattle as link
import native_visit
from native_check import loop_steps


def step(target, paths):
    paths(target, "check", "is_debug_end", "fn is_debug_end(kind: TokenKind) -> bool",
          "FieldStep", "Ends", "field_end_model", (), ("kind",))
    grind = "grind default_tactic"
    name = f"""inl ({grind}, known.constant_name.result, known.constant_name.ensures.model, {grind})"""
    cases = {"-then-constant_name": name, "-then-eq": name}
    for number in range(2, 6):
        result = "grind (with_elements, get_elem?-eq-get_or known.args.fields.saved 0)" if number == 3 else grind
        cases[f"-then-eq-{number}"] = "inr (" * (number - 1) + f"inl ({grind}, {result})" + ")" * (number - 1)
    other = " ".join([f"({grind})"] * 7)
    cases[""] = f"inr (inr (inr (inr (inr (field_other known.args.tok.kind {other}, {grind}, {grind})))))"
    evidence = {
        "-then-not-is_significant": f"({grind}) (inl ({grind}, refl))",
        "-then-is_debug_end": f"({grind}) (inr ({grind}, inl ({grind}, {grind})))",
    }
    for branch, case in cases.items():
        evidence[branch] = f"({grind}) (inr ({grind}, inr ({grind}, {case})))"
    paths(target, "check", "field_step",
          "fn field_step(source: &[u8], tok: Token, mut fields: Fields) -> Result<Fields, ParseError>",
          "FieldStep", "Step", "field_step_model", tuple(branch for branch in evidence if branch),
          ("source.now", "tok", "fields"), evidence=evidence)
    lib = target / "proofs/Lib.antt"
    lib.write_text(link.replace_once(lib.read_text(), "FieldStep use field_step_model",
                                     "FieldStep use field_step_model, field_other"))


def loop(target, paths):
    home = "from Rattle.seedbed_python.specs.FieldLoop use"
    inputs = "known.args.source.now known.args.tokens.now"
    bounds = "now.fields.braces ≤ now.index"
    at = "known.element-tokens.value"
    fields = "known.loop-index.fields"
    read = f"{inputs} known.loop-index.index {at} {fields}"
    need = f"""(grind default_tactic) known.element-tokens.is
            (subst (NeedsField known.args.source.now {at} {fields}.pending)
                known.if-not-needs_field.is known.needs_field.ensures.model)"""

    def visit(outcome):
        return f"""(visit_field {read} _ {need}
            (subst (SteppedField known.args.source.now {at} {fields})
                known.in_{outcome}-fields.is known.field_step-fields.ensures.model))"""

    init = f"(grind, grind, grind, begin_fields {inputs} _ (grind default_tactic))"
    more = f"""(grind default_tactic, grind default_tactic, grind default_tactic,
    more_fields {inputs} known.loop-index.index {fields} known.index.result"""
    skip = f"""{more} {fields} known.loop-index.invariant.3
        (skip_field {read} {need}) known.index.is)"""
    keep = f"""{more} known.in_ok-fields.field-0 known.loop-index.invariant.3
        {visit("ok")} known.index.is)"""
    loop_steps(target, "check_fields",
               (bounds + ";", bounds + " ×\n      WalkFields now.source.now now.tokens.now now.index now.fields;"),
               (f"{home} Walk as WalkFields", f"{home} begin_fields, more_fields, skip_field, visit_field",
                "from Rattle.seedbed_python.specs.FieldVisit use Needs as NeedsField",
                "from Rattle.seedbed_python.specs.FieldStep use Step as SteppedField"),
               (("loop-index-init", init), ("loop-index-preserved", skip), ("loop-index-preserved-2", keep)))
    paths(target, "check", "check_fields", "fn check_fields(source: &[u8], tokens: &[Token]) -> Result<(), ParseError>",
          "FieldLoop", "Finished", "end_fields", ("-in_err-fields",), ("source.now", "tokens.now"),
          witnesses=("loop-index.index", "loop-index.fields", "loop-index.invariant.3"), evidence={
              "-in_err-fields": f"(inl (known.in_err-fields.field-0, {visit('err')}, refl))",
              "": "(inr (grind default_tactic, refl))"})


def attach(target, paths):
    step(target, paths)
    native_visit.attach(target, paths)
    loop(target, paths)
    inputs = "known.args.source.now known.args.tokens.now"
    stream = f"subst (StreamDone {inputs}) (grind default_tactic) known.check_stream.ensures.model"
    retry = f"subst (StreamDone {inputs}) known.in-Err.is known.check_stream.ensures.model"
    ascii_test = ("subst (AsciiChecked known.args.source.now) known.if-ascii_source.is "
                  "known.ascii_source.ensures.model")
    before = (f"subst (Literals {inputs}) known.in_{{}}-check_literals.is"
              " known.check_literals.ensures.exact")
    evidence = {
        "-then-ascii_source": f"(inl ({stream}, inl ({ascii_test}, refl)))",
        "-in-Ok": f"(inl ({stream}, inr ({ascii_test}, known.check_fields.ensures.model)))",
        "-in_err-check_literals": f"""(inr (_, {retry},
        inl (known.in_err-check_literals.field-0, {before.format("err")}, refl)))""",
        "": f"""(inr (_, {retry},
        inr ({before.format("ok")}, known.check_fields-2.ensures.model)))""",
    }
    paths(target, "check", "check_tokens",
          "fn check_tokens(source: &[u8], tokens: &[Token]) -> Result<(), ParseError>",
          "CheckChain", "Checked", "checked_tokens", tuple(k for k in evidence if k),
          ("source.now", "tokens.now"), evidence=evidence, label="exact")
    lib = target / "proofs/Lib.antt"
    home = "from Rattle.seedbed_python.specs"
    lib.write_text(link.replace_once(lib.read_text(), f"{home}.CheckChain use checked_tokens",
                                     f"""{home}.CheckChain use checked_tokens, Literals
{home}.StreamLoop use Finished as StreamDone
{home}.AsciiSource use Ascii as AsciiChecked"""))
