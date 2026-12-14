import Proofs.Parser.FstringFullTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem sq_star_ref1 (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n [.star (.ref N)] acc q =
      (Spec.iterate (StepN st src toks N n) (toks.val.length + 1) q []).bind (plusK acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor, hl]
  congr 1
  funext res
  cases res <;> simp [plusK]

theorem starN_ev (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (q e : Nat) (L : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks N) toks.val.length [] q (.ok (.list L) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.star (.ref N)] acc q)
      (.ok (.seq (acc ++ [.list L])) e) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_star_ref1, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [plusK]

theorem starN_error (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : IterAns (StepN st src toks N) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.star (.ref N)] acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_star_ref1, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [plusK]

theorem starN_none (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (q f : Nat)
    (h : IterNone (StepN st src toks N) f [] q) :
    SQ st (specSrc src) (specToks toks) f [.star (.ref N)] acc q = none := by
  rw [sq_star_ref1, h (toks.val.length + 1)]
  rfl

end seedbed_python.parser
