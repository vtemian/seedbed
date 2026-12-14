import Proofs.Parser.FstringMiddleLoop
import Proofs.Parser.FstringFullStep
import Proofs.Parser.StarExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem sq_star_rest (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.star (.ref N) :: rest) acc q =
      (Spec.iterate (StepN st src toks N n) (toks.val.length + 1) q []).bind
        (plusKR st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor, hl]
  congr 1
  funext res
  cases res <;> simp [plusKR, SQ, Spec.Peg.isCut]

theorem starR_ok (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (L : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (h : IterAns (StepN st src toks N) toks.val.length [] q (.ok (.list L) e))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.star (.ref N) :: rest) acc q) x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_star_rest, hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Option.bind_some, plusKR]
  exact hm n (by scalar_tac)

theorem starR_error (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : IterAns (StepN st src toks N) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.star (.ref N) :: rest) acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_star_rest, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [plusKR]

theorem starR_none (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (q f : Nat)
    (h : IterNone (StepN st src toks N) f [] q) :
    SQ st (specSrc src) (specToks toks) f (.star (.ref N) :: rest) acc q = none := by
  rw [sq_star_rest, h (toks.val.length + 1)]
  rfl

theorem sq_end_tok (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
    (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) (hk : Spec.kindAt (specToks toks) q = some k) :
    SQ st (specSrc src) (specToks toks) n [.tok k] acc q = some (.ok (.seq (acc ++ [.tok q])) (q + 1)) := by
  rw [SQ_tok]
  simp [hk, SQ_nil]

theorem sq_end_tok_no (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
    (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) (hk : Spec.kindAt (specToks toks) q ≠ some k) :
    SQ st (specSrc src) (specToks toks) n [.tok k] acc q = some .fail := by
  rw [SQ_tok]
  simp [hk]

end seedbed_python.parser
