from native_check import append_loop_steps, loop_steps


def attach(target, paths):
    home = "from Rattle.seedbed_python.specs.NoEscape use"
    args = ("source.now", "start", "end")
    inputs = " ".join(f"known.args.{name}" for name in args)
    state = "now.source.now now.args.start now.args.end now.pos now.clean"
    native = f"escape_range.Walk {state}"
    loop_steps(target, "no_escape", (f"{native};", f"{native} ×\n      WalkClear {state};"),
               (f"{home} Walk as WalkClear", f"{home} clear_begin, clear_more"), ())
    begin = f"clear_begin {inputs} (grind default_tactic)"
    more = f"""clear_more {inputs} known.loop-pos.pos known.loop-pos.clean
        known.pos.result known.element-source.value known.loop-pos.invariant.3
        (grind default_tactic) (grind default_tactic) known.element-source.is known.pos.is"""
    append_loop_steps(target, "check-no_escape-loop-pos", (("init", begin), ("preserved", more)))
    paths(target, "check", "no_escape", "fn no_escape(source: &[u8], start: usize, end: usize) -> bool",
          "NoEscape", "Clear", "clear_end", ("-then-sub-lt32",), args, evidence={
              "-then-sub-lt32": "(inl (grind default_tactic, refl))",
              "": "(inr (known.loop-pos.pos, known.loop-pos.invariant.3, grind default_tactic))",
          })
