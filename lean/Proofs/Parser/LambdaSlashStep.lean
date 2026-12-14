import Proofs.Parser.LambdaSlashLoop
import Proofs.Parser.LambdaFollowAlt
import Proofs.Parser.ListRepeat
import Proofs.Parser.LambdaNoDefaultStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem SQ_plus_ref (N : Spec.Rule) (n : Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.plus (.ref N) :: rest) acc q =
      ((Spec.iterate (StepN st src toks N n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (kont st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor, hl]
  congr 1
  funext res
  cases res <;> simp [kont, SQ, Spec.Peg.isCut]

theorem SQ_follow (n : Nat) (follow : lambda.Follow) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st (specSrc src) (specToks toks) n [followPeg follow] acc p =
      if Spec.kindAt (specToks toks) p = some (followKind follow)
      then some (.ok (.seq (acc ++ [followTail follow p])) (followEnd follow p)) else some .fail := by
  cases follow
  · by_cases h : Spec.kindAt (specToks toks) p = some .Comma <;>
      simp [SQ, Spec.execSeq, Spec.exec, followPeg, followKind, followTail, followEnd, h]
  · by_cases h : Spec.kindAt (specToks toks) p = some .Colon <;>
      simp [SQ, Spec.execSeq, Spec.exec, followPeg, followKind, followTail, followEnd, h,
        Spec.aheadRes]

def slashAlt (follow : lambda.Follow) : Spec.Peg Spec.Rule :=
  .seq [.plus (.ref .lambda_param_no_default), .tok .Slash, followPeg follow]

theorem slash_eq (follow : lambda.Follow) (n pos : Nat) :
    cx st (specSrc src) (specToks toks) pos n (slashAlt follow) =
      ((Spec.iterate (StepN st src toks .lambda_param_no_default n) (toks.val.length + 1) pos []).map
        Spec.plusRes).bind
        (kont st (specSrc src) (specToks toks) n [.tok .Slash, followPeg follow] []) := by
  rw [slashAlt, cx_seq, SQ_plus_ref]

theorem slash_ok (follow : lambda.Follow) (pos e : Nat) (a : Spec.PTree Spec.Value)
    (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list (a :: rest)) e))
    (h1 : Spec.kindAt (specToks toks) e = some .Slash)
    (h2 : Spec.kindAt (specToks toks) (e + 1) = some (followKind follow)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAlt follow))
      (.ok (.seq [.list (a :: rest), .tok e, followTail follow (e + 1)]) (followEnd follow (e + 1))) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eq, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1, SQ_follow, h2]

theorem slash_fail_empty (follow : lambda.Follow) (pos e : Nat)
    (h : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos (.ok (.list []) e)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAlt follow)) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eq, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem slash_fail_slash (follow : lambda.Follow) (pos e : Nat) (a : Spec.PTree Spec.Value)
    (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list (a :: rest)) e))
    (h1 : Spec.kindAt (specToks toks) e ≠ some .Slash) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAlt follow)) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eq, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1]

theorem slash_fail_follow (follow : lambda.Follow) (pos e : Nat) (a : Spec.PTree Spec.Value)
    (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list (a :: rest)) e))
    (h1 : Spec.kindAt (specToks toks) e = some .Slash)
    (h2 : Spec.kindAt (specToks toks) (e + 1) ≠ some (followKind follow)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAlt follow)) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eq, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1, SQ_follow, h2]

theorem slash_error (follow : lambda.Follow) (pos : Nat)
    (h : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos .error) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAlt follow)) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eq, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem slash_none (follow : lambda.Follow) (pos f : Nat)
    (h : IterNone (StepN st src toks .lambda_param_no_default) f [] pos) :
    cx st (specSrc src) (specToks toks) pos f (slashAlt follow) = none := by
  rw [slash_eq, h (toks.val.length + 1)]
  rfl

end

end seedbed_python.parser
