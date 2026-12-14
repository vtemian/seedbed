import Proofs.Parser.LambdaSlashStep
import Proofs.Parser.LambdaWithDefaultLoop
import Proofs.Parser.LambdaMaybeDefaultLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem SQ_star_ref (N : Spec.Rule) (n : Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.star (.ref N) :: rest) acc q =
      (Spec.iterate (StepN st src toks N n) (toks.val.length + 1) q []).bind
        (kont st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor, hl]
  congr 1
  funext res
  cases res <;> simp [kont, SQ, Spec.Peg.isCut]

def slashDefAlt (follow : lambda.Follow) : Spec.Peg Spec.Rule :=
  .seq [.star (.ref .lambda_param_no_default), .plus (.ref .lambda_param_with_default), .tok .Slash,
    followPeg follow]

theorem sdef_eq (follow : lambda.Follow) (n pos : Nat) :
    cx st (specSrc src) (specToks toks) pos n (slashDefAlt follow) =
      (Spec.iterate (StepN st src toks .lambda_param_no_default n) (toks.val.length + 1) pos []).bind
        (kont st (specSrc src) (specToks toks) n
          [.plus (.ref .lambda_param_with_default), .tok .Slash, followPeg follow] []) := by
  rw [slashDefAlt, cx_seq, SQ_star_ref]

theorem sdef_second (follow : lambda.Follow) (n e : Nat) (accA : List (Spec.PTree Spec.Value)) :
    kont st (specSrc src) (specToks toks) n
      [.plus (.ref .lambda_param_with_default), .tok .Slash, followPeg follow] [] (.ok (.list accA) e) =
      ((Spec.iterate (StepN st src toks .lambda_param_with_default n) (toks.val.length + 1) e []).map
        Spec.plusRes).bind
        (kont st (specSrc src) (specToks toks) n [.tok .Slash, followPeg follow] [.list accA]) := by
  simp only [kont, List.nil_append]
  rw [SQ_plus_ref]

theorem sdef_ok (follow : lambda.Follow) (pos e1 e2 : Nat) (accA : List (Spec.PTree Spec.Value))
    (b : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks .lambda_param_with_default) toks.val.length [] e1
      (.ok (.list (b :: rest)) e2))
    (h1 : Spec.kindAt (specToks toks) e2 = some .Slash)
    (h2 : Spec.kindAt (specToks toks) (e2 + 1) = some (followKind follow)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAlt follow))
      (.ok (.seq [.list accA, .list (b :: rest), .tok e2, followTail follow (e2 + 1)])
        (followEnd follow (e2 + 1))) := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eq, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_second, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1, SQ_follow, h2]

theorem sdef_fail_empty (follow : lambda.Follow) (pos e1 e2 : Nat) (accA : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks .lambda_param_with_default) toks.val.length [] e1
      (.ok (.list []) e2)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAlt follow)) .fail := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eq, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_second, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem sdef_fail_slash (follow : lambda.Follow) (pos e1 e2 : Nat) (accA : List (Spec.PTree Spec.Value))
    (b : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks .lambda_param_with_default) toks.val.length [] e1
      (.ok (.list (b :: rest)) e2))
    (h1 : Spec.kindAt (specToks toks) e2 ≠ some .Slash) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAlt follow)) .fail := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eq, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_second, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1]

theorem sdef_fail_follow (follow : lambda.Follow) (pos e1 e2 : Nat) (accA : List (Spec.PTree Spec.Value))
    (b : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks .lambda_param_with_default) toks.val.length [] e1
      (.ok (.list (b :: rest)) e2))
    (h1 : Spec.kindAt (specToks toks) e2 = some .Slash)
    (h2 : Spec.kindAt (specToks toks) (e2 + 1) ≠ some (followKind follow)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAlt follow)) .fail := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eq, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_second, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1, SQ_follow, h2]

theorem sdef_error_A (follow : lambda.Follow) (pos : Nat)
    (hA : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos .error) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAlt follow)) .error := by
  obtain ⟨n₀, hn⟩ := hA
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eq, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [kont]

theorem sdef_error_B (follow : lambda.Follow) (pos e1 : Nat) (accA : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks .lambda_param_with_default) toks.val.length [] e1 .error) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAlt follow)) .error := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eq, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_second, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem sdef_none_A (follow : lambda.Follow) (pos f : Nat)
    (h : IterNone (StepN st src toks .lambda_param_no_default) f [] pos) :
    cx st (specSrc src) (specToks toks) pos f (slashDefAlt follow) = none := by
  rw [sdef_eq, h (toks.val.length + 1)]
  rfl

theorem sdef_none_B (follow : lambda.Follow) (pos e1 f : Nat) (accA : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks .lambda_param_no_default) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterNone (StepN st src toks .lambda_param_with_default) f [] e1) :
    cx st (specSrc src) (specToks toks) pos f (slashDefAlt follow) = none := by
  obtain ⟨n₀, hn⟩ := hA
  have hle := Spec.iterate_le
    (step := StepN st src toks .lambda_param_no_default f)
    (step' := StepN st src toks .lambda_param_no_default (max f n₀))
    (fun q => mono_run st (specSrc src) (specToks toks) q _ f (max f n₀) (Nat.le_max_left _ _))
    (toks.val.length + 1) (toks.val.length + 1) (Nat.le_refl _) pos []
  rw [hn (max f n₀) (toks.val.length + 1) (Nat.le_max_right _ _) (by scalar_tac)] at hle
  rw [sdef_eq]
  cases ha : Spec.iterate (StepN st src toks .lambda_param_no_default f) (toks.val.length + 1) pos [] with
  | none => rfl
  | some r =>
    have hr := hle r ha
    obtain rfl := Option.some.inj hr
    simp only [Option.bind_some]
    rw [sdef_second, hB (toks.val.length + 1)]
    rfl

end

end seedbed_python.parser
