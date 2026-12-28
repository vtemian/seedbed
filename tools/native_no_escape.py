from native_check import loop_steps


def attach(target, paths):
    home = "from Rattle.seedbed_python.specs.NoEscape use"
    args = ("source.now", "start", "end")
    inputs = " ".join(f"known.args.{name}" for name in args)
    bound = "now.pos ≤ now.args.end × now.args.end ≤ length now.source.now"
    loop_steps(target, "no_escape",
               (bound + ";", bound + " ×\n"
                "      WalkClear now.source.now now.args.start now.args.end now.pos now.clean;"),
               (f"{home} Walk as WalkClear", f"{home} clear_begin, clear_more"),
               (("loop-pos-init", f"""(grind default_tactic, grind default_tactic,
    clear_begin {inputs} (grind default_tactic))"""),
                ("loop-pos-preserved", f"""(grind default_tactic, grind default_tactic,
    clear_more {inputs} known.loop-pos.pos known.loop-pos.clean
        known.pos.result known.element-source.value known.loop-pos.invariant.2
        (grind default_tactic) (grind default_tactic) known.element-source.is known.pos.is)""")))
    paths(target, "check", "no_escape", "fn no_escape(source: &[u8], start: usize, end: usize) -> bool",
          "NoEscape", "Clear", "clear_end", ("-then-sub-lt32",), args, evidence={
              "-then-sub-lt32": "(inl (grind default_tactic, refl))",
              "": "(inr (known.loop-pos.pos, known.loop-pos.invariant.2, grind default_tactic))",
          })
