import Proofs.TypeScript.Lexical.StringDecode
import Proofs.TypeScript.Lexical.StringRun
import Spec.TypeScript.Lexical.StringSpans
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string

open Spec.TypeScript

def StringPost (src : Slice U8) (r : core.result.Result (Option StringLiteral) error.LexError)
    (expected : StringLiteralResult) : Prop :=
  specLex (Option.map specLiteral) r = expected.map (Option.map summary) ∧
  ∀ actual s, r = .Ok (some actual) → expected = .ok (some s) →
    s.spans.flatMap (·.bytes (specSource src)) = (specSpan actual.span).bytes (specSource src) ∧
    ∃ start last : Usize, start.val = actual.span.start.val + 1 ∧
      last.val + 1 = actual.span.stop.val ∧ Replays src actual.quote last start s.value

theorem scan_string_literal_spec (src : Slice U8) (pos : Usize) :
    scan_string_literal src pos ⦃ r =>
      StringPost src r (stringLiteral (specSource src) pos.val) ⦄ := by
  apply WP.spec_mono (read_string_spec src pos)
  intro r h
  refine ⟨h, ?_⟩
  rintro actual s rfl hs
  rw [hs] at h
  have he : specLiteral actual = summary s := Option.some.inj (Except.ok.inj h)
  have hspan : specSpan actual.span = s.span := congrArg Prod.fst he
  have hq : specQuote actual.quote = s.quote := congrArg (·.2.1) he
  obtain ⟨start, last, hp, hl, hr⟩ := literal_replays hs hq
  rw [← hspan] at hp hl
  exact ⟨hspan.symm ▸ stringLiteral_bytes hs, start, last, hp, hl, hr⟩

end seedbed_typescript.scanner.string
