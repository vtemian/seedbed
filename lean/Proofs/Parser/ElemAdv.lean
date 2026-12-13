import Proofs.Parser.SlicesStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem elem_adv (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (p q : Nat)
    (t : Spec.PTree Spec.Value) (hp : p ≤ toks.val.length)
    (h : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemS) (.ok t q)) : p < q := by
  obtain ⟨n0, hn⟩ := h
  have h0 := hn n0 (Nat.le_refl _)
  have hl : p ≤ (specToks toks).length := by simpa [specToks] using hp
  have a1 := Spec.run_adv (specSrc src) (specToks toks) (Spec.grammar st) (adv := Spec.Rule.advances)
    (Spec.grammar_body_advancing st) n0 p .slice hl rfl
  have a2 := Spec.run_adv (specSrc src) (specToks toks) (Spec.grammar st) (adv := Spec.Rule.advances)
    (Spec.grammar_body_advancing st) n0 p .starred_expression hl rfl
  simp only [cx, Spec.exec, Spec.execChoice, Spec.seedFor] at h0
  cases hs : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n0 [] p Spec.Rule.slice with
  | none => simp [hs] at h0
  | some r =>
    cases r with
    | ok t1 q1 =>
      simp only [hs, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq] at h0
      rw [← h0.2]
      exact a1 t1 q1 hs
    | cutFail => simp [hs] at h0
    | error => simp [hs] at h0
    | fail =>
      simp only [hs, Option.bind_some] at h0
      cases hs2 : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n0 [] p Spec.Rule.starred_expression with
      | none => simp [hs2] at h0
      | some r2 =>
        cases r2 with
        | ok t2 q2 =>
          simp only [hs2, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq] at h0
          rw [← h0.2]
          exact a2 t2 q2 hs2
        | cutFail => simp [hs2] at h0
        | error => simp [hs2] at h0
        | fail => simp [hs2] at h0

end seedbed_python.parser
