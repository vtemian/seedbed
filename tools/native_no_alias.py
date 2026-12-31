from native_check import append_loop_steps, loop_steps


def attach(target, paths):
    home = "from Rattle.seedbed_python.specs.NoAlias use"
    source = "known.args.source.now"
    start = "known.loop-start.start"
    end = "known.if-sub-gt256.end"
    args = f"{source} {start} {end}"
    window = """(grind only (known.loop-start-test.is, known.len.ensures.value), elim known.if-sub-gt256.branch [
          | inl long ↦ inl (grind only (known.len-end.ensures.value, long.if-sub-gt256.is), long.end-is)
          | inr short ↦ inr (grind only (known.len-end.ensures.value, short.if-sub-gt256.is),
              grind only (known.len-end.ensures.value, short.end-is)) ])"""
    ascii_span = f"""subst (AsciiWindow {args})
            {{way}}.if-not-ascii_span.is known.ascii_span.ensures.model"""
    alias_span = f"""subst (AliasWindow {args})
            {{way}}.if-not-no_alias_span.is {{way}}.no_alias_span.ensures.model"""
    passed = f"""(elim known.not-then-not-ascii_span.branch [
          | inl fast ↦ inl ({ascii_span.format(way="fast")})
          | inr wide ↦ inr ({ascii_span.format(way="wide")}, {alias_span.format(way="wide")}) ])"""
    native = "plain_source.Span now.source.now 0 now.start"
    loop_steps(target, "no_alias", (f"{native};", f"{native} ×\n      WalkWindow now.source.now now.start;"),
               (f"{home} Walk as WalkWindow", f"{home} window_begin, window_more",
                "from Rattle.seedbed_python.specs.AsciiSource use Ascii as AsciiWindow",
                "from Rattle.seedbed_python.specs.AliasSpan use Clear as AliasWindow"), ())
    more = f"""window_more {args} known.loop-start.invariant.2
        {window}
        {passed}"""
    append_loop_steps(target, "check-no_alias-loop-start", (("init", f"window_begin {source}"), ("preserved", more)))
    paths(target, "check", "no_alias", "fn no_alias(source: &[u8]) -> bool",
          "NoAlias", "Clear", "window_end", ("-then-not-no_alias_span",), ("source.now",),
          witnesses=("loop-start.start", "loop-start.invariant.2"), evidence={
              "-then-not-no_alias_span": f"""(inl ({end}, {window},
        {ascii_span.format(way="known")}, {alias_span.format(way="known")}, refl))""",
              "": "(inr (grind default_tactic, refl))",
          })
