import Proofs.Parser.ParamSlashWD
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def slashDefAltK (K : FollowKit) (rP rW : Spec.Rule) (follow : K.F) : Spec.Peg Spec.Rule :=
  .seq (.star (.ref rP) :: .plus (.ref rW) :: .tok .Slash :: K.pegs follow)

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem SQ_star_ref_k (N : Spec.Rule) (n : Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.star (.ref N) :: rest) acc q =
      (Spec.iterate (StepN st src toks N n) (toks.val.length + 1) q []).bind
        (kont st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor, hl]
  congr 1
  funext res
  cases res <;> simp [kont, SQ, Spec.Peg.isCut]

variable (K : FollowKit) (rP rW : Spec.Rule)

theorem sdef_eqK (follow : K.F) (n pos : Nat) :
    cx st (specSrc src) (specToks toks) pos n (slashDefAltK K rP rW follow) =
      (Spec.iterate (StepN st src toks rP n) (toks.val.length + 1) pos []).bind
        (kont st (specSrc src) (specToks toks) n
          (.plus (.ref rW) :: .tok .Slash :: K.pegs follow) []) := by
  rw [slashDefAltK, cx_seq, SQ_star_ref_k]

theorem sdef_secondK (follow : K.F) (n e : Nat) (accA : List (Spec.PTree Spec.Value)) :
    kont st (specSrc src) (specToks toks) n
      (.plus (.ref rW) :: .tok .Slash :: K.pegs follow) [] (.ok (.list accA) e) =
      ((Spec.iterate (StepN st src toks rW n) (toks.val.length + 1) e []).map
        Spec.plusRes).bind
        (kont st (specSrc src) (specToks toks) n (.tok .Slash :: K.pegs follow) [.list accA]) := by
  simp only [kont, List.nil_append]
  rw [SQ_plus_ref_k]

theorem sdef_okK (follow : K.F) (pos e1 e2 : Nat) (accA : List (Spec.PTree Spec.Value))
    (b : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks rP) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks rW) toks.val.length [] e1
      (.ok (.list (b :: rest)) e2))
    (h1 : Spec.kindAt (specToks toks) e2 = some .Slash)
    (h2 : Spec.kindAt (specToks toks) (e2 + 1) = some (K.kind follow)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAltK K rP rW follow))
      (.ok (.seq ([.list accA, .list (b :: rest), .tok e2] ++ K.tails follow (e2 + 1)))
        (e2 + 1 + K.w follow)) := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eqK, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_secondK, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1, sq_follow_k, h2]

theorem sdef_fail_emptyK (follow : K.F) (pos e1 e2 : Nat) (accA : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks rP) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks rW) toks.val.length [] e1
      (.ok (.list []) e2)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAltK K rP rW follow)) .fail := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eqK, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_secondK, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem sdef_fail_slashK (follow : K.F) (pos e1 e2 : Nat) (accA : List (Spec.PTree Spec.Value))
    (b : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks rP) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks rW) toks.val.length [] e1
      (.ok (.list (b :: rest)) e2))
    (h1 : Spec.kindAt (specToks toks) e2 ≠ some .Slash) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAltK K rP rW follow)) .fail := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eqK, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_secondK, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1]

theorem sdef_fail_followK (follow : K.F) (pos e1 e2 : Nat) (accA : List (Spec.PTree Spec.Value))
    (b : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks rP) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks rW) toks.val.length [] e1
      (.ok (.list (b :: rest)) e2))
    (h1 : Spec.kindAt (specToks toks) e2 = some .Slash)
    (h2 : Spec.kindAt (specToks toks) (e2 + 1) ≠ some (K.kind follow)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAltK K rP rW follow)) .fail := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eqK, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_secondK, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1, sq_follow_k, h2]

theorem sdef_error_AK (follow : K.F) (pos : Nat)
    (hA : IterAns (StepN st src toks rP) toks.val.length [] pos .error) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAltK K rP rW follow)) .error := by
  obtain ⟨n₀, hn⟩ := hA
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eqK, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [kont]

theorem sdef_error_BK (follow : K.F) (pos e1 : Nat) (accA : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks rP) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterAns (StepN st src toks rW) toks.val.length [] e1 .error) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashDefAltK K rP rW follow)) .error := by
  obtain ⟨n₀, hn⟩ := hA
  obtain ⟨m₀, hm⟩ := hB
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sdef_eqK, hn n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_left _ _) hn') (by scalar_tac)]
  simp only [Option.bind_some]
  rw [sdef_secondK, hm n (toks.val.length + 1) (Nat.le_trans (Nat.le_max_right _ _) hn') (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem sdef_none_AK (follow : K.F) (pos f : Nat)
    (h : IterNone (StepN st src toks rP) f [] pos) :
    cx st (specSrc src) (specToks toks) pos f (slashDefAltK K rP rW follow) = none := by
  rw [sdef_eqK, h (toks.val.length + 1)]
  rfl

theorem sdef_none_BK (follow : K.F) (pos e1 f : Nat) (accA : List (Spec.PTree Spec.Value))
    (hA : IterAns (StepN st src toks rP) toks.val.length [] pos
      (.ok (.list accA) e1))
    (hB : IterNone (StepN st src toks rW) f [] e1) :
    cx st (specSrc src) (specToks toks) pos f (slashDefAltK K rP rW follow) = none := by
  obtain ⟨n₀, hn⟩ := hA
  have hle := Spec.iterate_le
    (step := StepN st src toks rP f)
    (step' := StepN st src toks rP (max f n₀))
    (fun q => mono_run st (specSrc src) (specToks toks) q _ f (max f n₀) (Nat.le_max_left _ _))
    (toks.val.length + 1) (toks.val.length + 1) (Nat.le_refl _) pos []
  rw [hn (max f n₀) (toks.val.length + 1) (Nat.le_max_right _ _) (by scalar_tac)] at hle
  rw [sdef_eqK]
  cases ha : Spec.iterate (StepN st src toks rP f) (toks.val.length + 1) pos [] with
  | none => rfl
  | some r =>
    have hr := hle r ha
    obtain rfl := Option.some.inj hr
    simp only [Option.bind_some]
    rw [sdef_secondK, hB (toks.val.length + 1)]
    rfl

end

end seedbed_python.parser
