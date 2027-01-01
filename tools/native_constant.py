from native_check import append_loop_steps, loop_steps


def word(target, paths):
    module = "from Rattle.seedbed_python.specs.ConstantWord use"
    args = ("source.now", "start", "end", "word.now")
    inputs = " ".join(f"known.args.{name}" for name in args)
    state = "known.loop-index.index known.loop-index.pos"
    letter = "known.constant_letter-letter.result"
    read = "(grind default_tactic, known.element-word.is, known.constant_letter-letter.ensures.model)"
    begin = f"word_begin {inputs} (grind default_tactic)"
    more = f"""word_more {inputs} {state}
        {letter} known.element-word.value known.loop-index.invariant.2 {read}
        known.index.result known.pos.result (grind default_tactic) (grind default_tactic)
        (grind default_tactic) (grind default_tactic)"""
    args_now = "now.source.now now.args.start now.args.end now.word.now now.index now.pos"
    native = f"constant_match.Walk {args_now}"
    loop_steps(target, "constant_word", (f"{native};", f"{native} ×\n      WalkWord {args_now};"),
               (f"{module} Walk as WalkWord", f"{module} word_begin, word_more"),
               (), prefix="lexer-name")
    append_loop_steps(target, "lexer-name-constant_word-loop-index", (("init", begin), ("preserved", more)))
    walked = "(inr (known.loop-index.index, known.loop-index.pos, known.loop-index.invariant.2,"
    paths(target, "lexer/name", "constant_word",
          "fn constant_word(source: &[u8], start: usize, end: usize, word: &[u8]) -> bool",
          "ConstantWord", "Match", "word_model", ("-then-sub-len", "-then-letter-sub"), args,
          evidence={
              "-then-sub-len": "(inl (grind default_tactic, refl))",
              "-then-letter-sub": f"""{walked}
        inl ({letter}, known.element-word.value, {read}, grind default_tactic, refl)))""",
              "": f"""{walked}
        inr (grind default_tactic, grind default_tactic)))""",
          })


def names(target, paths):
    second = "way.constant_word-else-constant_word"
    third = second + "-2"
    more = f"way.if-constant_word.is, ({second}.result, {second}.ensures.model"
    last = f"""inr ({more}, inr (way.if-constant_word-else-constant_word.is,
              ({third}.result, {third}.ensures.model,
               grind only (hit.value-is, way.if-constant_word-else-constant_word-2.is)))))"""
    paths(target, "lexer/name", "constant_name",
          "pub(crate) fn constant_name(source: &[u8], start: usize, end: usize) -> bool",
          "ConstantName", "Name", "constant_name_model", (), ("source.now", "start", "end"),
          witnesses=("constant_word.result", "constant_word.ensures.model"), evidence=f"""(elim known.after-if-constant_word.branch [
      | inl hit ↦ elim hit.after-if-constant_word-2.branch [
          | inl both ↦ elim both.after-if-constant_word-3.branch [
              | inl way ↦ inl (way.if-constant_word.is, hit.value-is)
              | inr way ↦ inr ({more}, inl (way.if-constant_word-else-constant_word.is, hit.value-is))) ]
          | inr way ↦ {last} ]
      | inr way ↦ {last.replace("hit.value-is", "way.value-is")} ])""")
