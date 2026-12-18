import Proofs.Parser.ParamParamsAlt0
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable {src : List Nat} {toks : List Spec.Tok} {p : Nat} {R : Spec.Rule}
  {a b : Spec.Peg Spec.Rule} {rest : List (Spec.Peg Spec.Rule)}
  (hl : Spec.pythonGrammar.leftRec R = false)
  (hb : Spec.pythonGrammar.body R = .choice ([a] ++ [b]))

include hl hb

private theorem shared_ref_fail (ha : Eventually (fun n => cx src toks p n a) .fail)
    (hb' : Eventually (fun n => cx src toks p n b) .fail) :
    Eventually (fun n => cx src toks p n (.seq (.ref R :: rest))) .fail := by
  apply ev_ref_fail src toks R rest [] p
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb'
  refine ⟨max i j + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl, hm⟩ := succ_of_le hn
  beta_reduce
  rw [chain_run src toks R p [a] b hl hb m]
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hm
  simp [chainTo, hi m hm₁, hj m hm₂, chooseNext, Spec.ruleRes]

private theorem shared_ref_error (ha : Eventually (fun n => cx src toks p n a) .error) :
    Eventually (fun n => cx src toks p n (.seq (.ref R :: rest))) .error := by
  apply ev_ref_error src toks R rest [] p
  obtain ⟨i, hi⟩ := ha
  refine ⟨i + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl, hm⟩ := succ_of_le hn
  beta_reduce
  rw [chain_run src toks R p [a] b hl hb m]
  simp [chainTo, hi m hm, chooseNext, Spec.ruleRes]

private theorem shared_ref_none {f : Nat} (ha : cx src toks p f a = none) :
    cx src toks p f (.seq (.ref R :: rest)) = none := by
  apply ev_ref_none src toks R rest [] p f
  cases f with
  | zero => simp [Spec.run]
  | succ m =>
    rw [chain_run src toks R p [a] b hl hb m]
    have h : cx src toks p m a = none := by
      cases hc : cx src toks p m a with
      | none => rfl
      | some x =>
        have hle := cx_mono src toks p a m (m + 1) (Nat.le_succ _) x hc
        exact absurd (ha.symm.trans hle) (by simp)
    simp [chainTo, h]
end

section
variable (src : Slice U8) (toks : alloc.vec.Vec token.Token) {p q r f : Nat}
  {xs ys : List (Spec.PTree Spec.Value)}

theorem dp_shared_alt0_fail
    (hA : IterAns (StepN src toks .param_no_default) toks.val.length [] p (.ok (.list xs) q))
    (hk : Spec.kindAt (specToks toks) q ≠ some .Slash) :
    Eventually (fun n => cx (specSrc src) (specToks toks) p n dp_paramsAlt0) .fail := by
  have h (follow : parameter.Follow) : Eventually (fun n => cx (specSrc src) (specToks toks) p n
      (slashAltK defSlashKit .param_no_default follow)) .fail := by
    cases xs with
    | nil => exact slash_fail_emptyK src toks defSlashKit _ follow _ _ hA
    | cons a rest => exact slash_fail_slashK src toks defSlashKit _ follow _ _ a rest hA hk
  exact shared_ref_fail slashNDFam.slash_leftRec slashNDFam.slash_body (h .Comma) (h .Rpar)

theorem dp_shared_alt0_error
    (hA : IterAns (StepN src toks .param_no_default) toks.val.length [] p .error) :
    Eventually (fun n => cx (specSrc src) (specToks toks) p n dp_paramsAlt0) .error :=
  shared_ref_error slashNDFam.slash_leftRec slashNDFam.slash_body
    (slash_errorK src toks defSlashKit _ parameter.Follow.Comma _ hA)

theorem dp_shared_alt0_none (hA : IterNone (StepN src toks .param_no_default) f [] p) :
    cx (specSrc src) (specToks toks) p f dp_paramsAlt0 = none :=
  shared_ref_none slashNDFam.slash_leftRec slashNDFam.slash_body
    (slash_noneK src toks defSlashKit _ parameter.Follow.Comma _ _ hA)

theorem dp_shared_alt1_fail
    (hA : IterAns (StepN src toks .param_no_default) toks.val.length [] p (.ok (.list xs) q))
    (hB : IterAns (StepN src toks .param_with_default) toks.val.length [] q (.ok (.list ys) r))
    (hk : Spec.kindAt (specToks toks) r ≠ some .Slash) :
    Eventually (fun n => cx (specSrc src) (specToks toks) p n dp_paramsAlt1) .fail := by
  have h (follow : parameter.Follow) : Eventually (fun n => cx (specSrc src) (specToks toks) p n
      (slashDefAltK defSlashKit .param_no_default .param_with_default follow)) .fail := by
    cases ys with
    | nil => exact sdef_fail_emptyK src toks defSlashKit _ _ follow _ _ _ xs hA hB
    | cons b rest => exact sdef_fail_slashK src toks defSlashKit _ _ follow _ _ _ xs b rest hA hB hk
  exact shared_ref_fail slashWDFam.slash_leftRec slashWDFam.slash_body (h .Comma) (h .Rpar)

theorem dp_shared_alt1_error
    (hA : IterAns (StepN src toks .param_no_default) toks.val.length [] p (.ok (.list xs) q))
    (hB : IterAns (StepN src toks .param_with_default) toks.val.length [] q .error) :
    Eventually (fun n => cx (specSrc src) (specToks toks) p n dp_paramsAlt1) .error :=
  shared_ref_error slashWDFam.slash_leftRec slashWDFam.slash_body
    (sdef_error_BK src toks defSlashKit _ _ parameter.Follow.Comma _ _ xs hA hB)

theorem dp_shared_alt1_none
    (hA : IterAns (StepN src toks .param_no_default) toks.val.length [] p (.ok (.list xs) q))
    (hB : IterNone (StepN src toks .param_with_default) f [] q) :
    cx (specSrc src) (specToks toks) p f dp_paramsAlt1 = none :=
  shared_ref_none slashWDFam.slash_leftRec slashWDFam.slash_body
    (sdef_none_BK src toks defSlashKit _ _ parameter.Follow.Comma _ _ _ xs hA hB)

end
end seedbed_python.parser
