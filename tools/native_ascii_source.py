from native_check import append_loop_steps, loop_steps

ARGS = ("source.now", "start", "end")
INPUTS = " ".join(f"known.args.{name}" for name in ARGS)
READ = "(grind default_tactic, grind default_tactic, known.element-source.is)"


def ascii_span(target, paths):
    home = "from Rattle.seedbed_python.specs.AsciiSource use"
    args = "now.source.now now.args.start now.args.end now.pos now.clean"
    native = f"plain_source.Fast {args}"
    loop_steps(target, "ascii_span", (f"{native};", f"{native} ×\n      WalkAscii {args};"),
               (f"{home} Walk as WalkAscii", f"{home} ascii_begin, ascii_more"), ())
    begin = f"ascii_begin {INPUTS} (grind default_tactic) (grind default_tactic)"
    more = f"""ascii_more {INPUTS} known.loop-pos.pos known.loop-pos.clean
        known.pos.result known.element-source.value known.loop-pos.invariant.2
        (grind default_tactic) (grind default_tactic) known.element-source.is known.pos.is"""
    append_loop_steps(target, "check-ascii_span-loop-pos", (("init", begin), ("preserved", more)))
    paths(target, "check", "ascii_span", "fn ascii_span(source: &[u8], start: usize, end: usize) -> bool",
          "AsciiSource", "Ascii", "ascii_end", ("-then-start-end",), ARGS, evidence={
              "-then-start-end": "(inl (grind default_tactic, refl))",
              "": "(inr (known.loop-pos.pos, known.loop-pos.invariant.2, grind default_tactic))",
          })


def alias_span(target, paths):
    home = "from Rattle.seedbed_python.specs.AliasSpan use"
    native = "plain_source.Span now.source.now now.args.start now.pos"
    loop_steps(target, "no_alias_span",
               (f"{native};", f"{native} ×\n"
                "      WalkAlias now.source.now now.args.start now.args.end now.pos;"),
               (f"{home} Walk as WalkAlias", f"{home} alias_begin, alias_more"), ())
    begin = f"alias_begin {INPUTS} (grind default_tactic)"
    more = f"""alias_more {INPUTS} known.loop-pos.pos known.pos.result known.element-source.value
        known.loop-pos.invariant.3 {READ}
        (elim known.if-source-ge128.branch [
          | inl way ↦ inr (way.if-source-ge128.is, way.constant_letter-letter.result,
              way.constant_letter-letter.ensures.model, way.if-letter-lt128.is)
          | inr way ↦ inl way.if-source-ge128.is ])
        known.pos.is"""
    append_loop_steps(target, "check-no_alias_span-loop-pos", (("init", begin), ("preserved", more)))
    walk = "(inr (known.loop-pos.pos, known.loop-pos.invariant.3,"
    paths(target, "check", "no_alias_span", "fn no_alias_span(source: &[u8], start: usize, end: usize) -> bool",
          "AliasSpan", "Clear", "alias_end", ("-then-end-len", "-then-letter-lt128"), ARGS, evidence={
              "-then-end-len": "(inl (grind default_tactic, refl))",
              "-then-letter-lt128": f"""{walk}
        inr (known.element-source.value, {READ}, known.if-source-ge128.is, known.constant_letter-letter.result,
            known.constant_letter-letter.ensures.model, known.if-letter-lt128.is, refl)))""",
              "": f"{walk} inl (grind default_tactic, refl)))",
          })


def attach(target, paths):
    ascii_span(target, paths)
    alias_span(target, paths)
