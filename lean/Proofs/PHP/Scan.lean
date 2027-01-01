import Proofs.PHP.Inside
import Spec.PHP.Scan
open Aeneas Aeneas.Std Result

namespace seedbed_php.initial

def expand : Nat → List Token → List Spec.PHP.Initial.Token
  | pos, [] => [⟨.eof, pos, pos⟩]
  | pos, t :: ts => specToken pos t :: expand t.stop.val ts

def specTokens (ts : alloc.vec.Vec Token) := expand 0 ts.val

@[step]
theorem next_token_spec (src : Slice U8) (pos : Usize) (script : Bool) :
    next_token src pos script ⦃ r => r.map (specToken pos.val) =
      Spec.PHP.Initial.nextToken ((specSource src).drop pos.val) pos.val script ⦄ := by
  unfold next_token Spec.PHP.Initial.nextToken
  cases script
  · simp only [Bool.false_eq_true, ite_false]
    step as ⟨t, ht⟩
    simp [ht]
  · exact next_inside_spec src pos

@[step]
theorem script_after_spec (k : Kind) :
    script_after k ⦃ r => r = Spec.PHP.Initial.scriptAfter (specKind k) ⦄ := by
  cases k <;> simp [script_after, specKind, Spec.PHP.Initial.scriptAfter]

private theorem scan_loop_spec (src : Slice U8) (pos : Usize) (script : Bool)
    (ts : alloc.vec.Vec Token) (front : List Spec.PHP.Initial.Token)
    (fit : ts.val.length ≤ pos.val)
    (prev : ∀ tail, expand 0 (ts.val ++ tail) = front ++ expand pos.val tail) :
    scan_loop src ts pos script ⦃ r => r.map specTokens =
      (Spec.PHP.Initial.scan ((specSource src).drop pos.val) pos.val script).map (front ++ ·) ⦄ := by
  unfold scan_loop
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  next =>
    have hp : pos.val < (specSource src).length := by scalar_tac
    have ne : (specSource src).drop pos.val ≠ [] := by
      rw [List.drop_eq_getElem_cons hp]
      exact List.cons_ne_nil _ _
    have hs := Spec.PHP.Initial.scan_step ne pos.val script
    step as ⟨o, ho⟩
    rw [← ho] at hs
    cases o with
    | none =>
      change Spec.PHP.Initial.scan _ _ _ = none at hs
      simp [hs]
    | some t =>
      obtain ⟨lo, hi, eq⟩ := hs
      change pos.val < t.stop.val at lo
      change t.stop.val ≤ pos.val + ((specSource src).drop pos.val).length at hi
      rw [List.length_drop, Nat.add_sub_of_le hp.le] at hi
      have room : ts.val.length < Usize.max := by scalar_tac
      step as ⟨mode, hm⟩
      step with alloc.vec.Vec.push_spec ts t room as ⟨acc, ha⟩
      have fit' : acc.val.length ≤ t.stop.val := by
        rw [ha, List.length_append, List.length_singleton]
        exact Nat.lt_of_le_of_lt fit lo
      have prev' : ∀ tail, expand 0 (acc.val ++ tail) =
          (front ++ [specToken pos.val t]) ++ expand t.stop.val tail := by
        intro tail
        rw [ha, List.append_assoc, prev]
        simp [expand]
      apply WP.spec_mono (scan_loop_spec src t.stop mode acc _ fit' prev')
      intro res h
      rw [h, eq]
      simp only [List.drop_drop, specToken, Nat.add_sub_of_le lo.le, hm]
      simp [Option.map_map, Function.comp_def]
  next =>
    have hp : (specSource src).length ≤ pos.val := by scalar_tac
    rw [List.drop_eq_nil_of_le hp, Spec.PHP.Initial.scan_empty]
    simpa [specTokens, expand] using prev []
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left hp lo

@[step]
theorem scan_spec (src : Slice U8) :
    scan src ⦃ r => r.map specTokens = Spec.PHP.Initial.scan (specSource src) 0 false ⦄ := by
  unfold scan
  apply WP.spec_mono (scan_loop_spec src 0#usize false _ [] (Nat.zero_le _) (fun _ => rfl))
  intro r h
  simpa using h

end seedbed_php.initial
