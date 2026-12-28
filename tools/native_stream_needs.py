import link_rattle as link

SPECIAL = ("String", "FstringStart", "FstringMiddle", "FstringEnd", "TstringStart", "TstringMiddle",
           "TstringEnd", "Exclamation")


def attach(target, paths):
    from native_check import other_chain, other_kind, way_chain

    leaf = "λ i. KindSpecial ({way}.is i)"
    hits = way_chain("hit.matches!in-String.is", len(SPECIAL), leaf)
    other = other_chain(target, len(SPECIAL), leaf)
    judged = "known.args.kind known.args.run known.args.bang"
    paths(target, "check", "needs_check", "fn needs_check(kind: TokenKind, run: Run, bang: Bang) -> bool",
          "StreamNeeds", "Basic", "needs_model", (), ("kind", "run", "bang"), evidence=f"""(elim known.after-if-open.branch [
        inl way ↦ wanted_value {judged} _ _ way.value-is (elim way.after-if-open-2.branch [
            inl way ↦ elim way.after-if-open-3.branch [
                inl way ↦ elim way.after-if-open-4.branch [
                    inl way ↦ wanted_open {judged} way.if-open.is
                    | inr way ↦ wanted_bytes {judged} way.if-open.is way.if-bytes.is ]
                | inr way ↦ wanted_bang {judged} way.if-open.is way.if-bytes.is way.if-waiting.is ]
            | inr way ↦ wanted_kind {judged} _ way.if-open.is way.if-bytes.is way.if-waiting.is
                (elim way.matches!match-kind.branch [ inl hit ↦ {hits}
                    | inr miss ↦ absurd (grind only (miss.value-is, way.matches!if.is)) ]) ])
        | inr way ↦ wanted_value {judged} _ _ way.value-is (wanted_kind {judged} _
            way.if-open.is way.if-bytes.is way.if-waiting.is
            (elim way.matches!match-kind.branch [ inl hit ↦ absurd (grind only (hit.value-is, way.matches!if.is))
                | inr miss ↦ {other} ])) ])""")
    lib = target / "proofs/Lib.antt"
    lib.write_text(link.replace_once(lib.read_text(), "StreamNeeds use needs_model",
                                     "StreamNeeds use needs_model, wanted_open, wanted_bytes, wanted_bang, wanted_kind, wanted_value,\n    special as KindSpecial"))
    paths(target, "check", "stream_needed", "fn stream_needed(tok: Token, run: Run, bang: Bang) -> bool",
          "StreamNeeds", "Needs", "stream_model", ("-then-needs_check", "-then-not-matches"),
          ("tok", "run", "bang"), witnesses=("needs_check.result", "needs_check.ensures.model"), evidence={
              "-then-needs_check": "(inl (known.if-needs_check.is, refl))",
              "-then-not-matches": f"(inr (known.if-needs_check.is, inl ({other_kind(target)}, refl)))",
              "": "(inr (known.if-needs_check.is, inr (grind default_tactic, grind default_tactic)))",
          })
