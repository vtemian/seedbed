from native_check import loop_steps


def attach(target, paths):
    home = "from Rattle.seedbed_python.specs.AsciiSource use"
    source = "known.args.source.now"
    loop_steps(target, "ascii_source",
               ("loop-pos = λ now. Unit {0};", "loop-pos = λ now. WalkAscii now.source.now now.pos now.clean;"),
               (f"{home} Walk as WalkAscii", f"{home} ascii_begin, ascii_more"),
               (("loop-pos-init", f"ascii_begin {source}"),
                ("loop-pos-preserved", f"""ascii_more {source} known.loop-pos.pos known.loop-pos.clean
    known.pos.result known.element-source.value known.loop-pos.invariant
    (grind default_tactic) known.element-source.is known.pos.is""")))
    paths(target, "check", "ascii_source", "fn ascii_source(source: &[u8]) -> bool",
          "AsciiSource", "Ascii", "ascii_end", (), ("source.now",),
          witnesses=("loop-pos.pos", "loop-pos.invariant"))
