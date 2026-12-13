import Proofs.Parser.FileRust
import Proofs.Parser.Assembly
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem refusal_correct (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (hs : StubsAgree st toks src) (s : Parser) (he : EndsEof toks)
    (hg : Good toks s) (hl : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) noSeeds (viewOf s) s.memo.val)
    (hso : MemoSolid toks s.memo.val) (h0 : 0 < toks.val.length) :
    refusal src s ⦃ r s' =>
      (∀ e, r = .Ok e → ∃ o, e = .InvalidSyntax o) ∧
      (∀ o, r = .Err (.InvalidSyntax o) → True) ∧
      (∀ o, r = .Err (.TooDeep o) →
        Spec.parseRule (Spec.grammar st) (specSrc src) (specToks toks) (MAX_DEPTH.val / 2)
          .statements 0 = none) ∧
      (r = .Err .TooLarge → (viewOf s').Big) ⦄ := by
  unfold refusal
  step with parse_statements_spec st toks src hr hs MAX_DEPTH noSeeds s 0#usize he
    (fun _ _ _ h => by simp [noSeeds] at h) hg h0 hl hm hso as ⟨r0, s1, p1⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    simp only []
    cases v with
    | none =>
      simp only []
      step*
    | some hit =>
      simp only []
      step*
  | Break e =>
    step as ⟨r1, r1_post⟩
    obtain ⟨_, _, _, _, _, hag, _⟩ := p1
    rcases e with x | e'
    · cases x
    · have hr0 : r0 = .Err e' := by simpa [unbranch] using hcf
      rw [hr0] at hag
      have h1 : r1 = .Err e' := by simpa [resErr] using r1_post
      rw [h1]
      cases e' with
      | InvalidSyntax o => simp
      | TooDeep o => simpa [AgreesL] using hag
      | TooLarge => simpa [AgreesL] using hag

end seedbed_python.parser
