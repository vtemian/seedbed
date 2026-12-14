import Proofs.Parser.LambdaStarKwds
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem ev_star_ok (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p e : Nat) (L : List (Spec.PTree Spec.Value)) (T : Spec.Res Spec.Value)
    (h : IterAns (StepN st src toks N) toks.val.length [] p (.ok (.list L) e))
    (hT : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) T) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.star (.ref N) :: rest) acc p) T := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hT
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [SQ_star_ref, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some, kont]
  exact hm n (Nat.le_trans (Nat.le_max_right _ _) hn')

theorem ev_star_err (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p : Nat) (h : IterAns (StepN st src toks N) toks.val.length [] p .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.star (.ref N) :: rest) acc p) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [SQ_star_ref, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [kont]

theorem none_star_here (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p f : Nat) (h : IterNone (StepN st src toks N) f [] p) :
    SQ st (specSrc src) (specToks toks) f (.star (.ref N) :: rest) acc p = none := by
  rw [SQ_star_ref, h (toks.val.length + 1)]
  rfl

theorem none_star_after (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p e f : Nat) (L : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks N) toks.val.length [] p (.ok (.list L) e))
    (hT : SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e = none) :
    SQ st (specSrc src) (specToks toks) f (.star (.ref N) :: rest) acc p = none := by
  obtain ⟨n₀, hn⟩ := h
  have hle := Spec.iterate_le
    (step := StepN st src toks N f) (step' := StepN st src toks N (max f n₀))
    (fun q => mono_run st (specSrc src) (specToks toks) q _ f (max f n₀) (Nat.le_max_left _ _))
    (toks.val.length + 1) (toks.val.length + 1) (Nat.le_refl _) p []
  rw [hn (max f n₀) (toks.val.length + 1) (Nat.le_max_right _ _) (by scalar_tac)] at hle
  rw [SQ_star_ref]
  cases ha : Spec.iterate (StepN st src toks N f) (toks.val.length + 1) p [] with
  | none => rfl
  | some r =>
    obtain rfl := Option.some.inj (hle r ha)
    simp only [Option.bind_some, kont]
    exact hT

theorem ev_plus_ok (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p e : Nat) (b : Spec.PTree Spec.Value) (L : List (Spec.PTree Spec.Value)) (T : Spec.Res Spec.Value)
    (h : IterAns (StepN st src toks N) toks.val.length [] p (.ok (.list (b :: L)) e))
    (hT : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list (b :: L)]) e) T) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (.ref N) :: rest) acc p) T := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hT
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [SQ_plus_ref, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.map_some, Option.bind_some, Spec.plusRes, kont]
  exact hm n (Nat.le_trans (Nat.le_max_right _ _) hn')

theorem ev_plus_empty (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p e : Nat) (h : IterAns (StepN st src toks N) toks.val.length [] p (.ok (.list []) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (.ref N) :: rest) acc p) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [SQ_plus_ref, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem ev_plus_err (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p : Nat) (h : IterAns (StepN st src toks N) toks.val.length [] p .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (.ref N) :: rest) acc p) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [SQ_plus_ref, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem none_plus_here (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p f : Nat) (h : IterNone (StepN st src toks N) f [] p) :
    SQ st (specSrc src) (specToks toks) f (.plus (.ref N) :: rest) acc p = none := by
  rw [SQ_plus_ref, h (toks.val.length + 1)]
  rfl

theorem none_plus_after (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p e f : Nat) (b : Spec.PTree Spec.Value) (L : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks N) toks.val.length [] p (.ok (.list (b :: L)) e))
    (hT : SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list (b :: L)]) e = none) :
    SQ st (specSrc src) (specToks toks) f (.plus (.ref N) :: rest) acc p = none := by
  obtain ⟨n₀, hn⟩ := h
  have hle := Spec.iterate_le
    (step := StepN st src toks N f) (step' := StepN st src toks N (max f n₀))
    (fun q => mono_run st (specSrc src) (specToks toks) q _ f (max f n₀) (Nat.le_max_left _ _))
    (toks.val.length + 1) (toks.val.length + 1) (Nat.le_refl _) p []
  rw [hn (max f n₀) (toks.val.length + 1) (Nat.le_max_right _ _) (by scalar_tac)] at hle
  rw [SQ_plus_ref]
  cases ha : Spec.iterate (StepN st src toks N f) (toks.val.length + 1) p [] with
  | none => rfl
  | some r =>
    obtain rfl := Option.some.inj (hle r ha)
    simp only [Option.map_some, Option.bind_some, Spec.plusRes, kont]
    exact hT

end

end seedbed_python.parser
