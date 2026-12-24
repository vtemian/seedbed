import Proofs.TypeScript.Parser.Bounds

namespace seedbed_typescript.parser.expression

open Spec.TypeScript Spec.TypeScript.Initial

private theorem type_parameters_bounds {src : Source} {depth pos q : Nat} {ctx : Context}
    {v : Initial.Delimited} {tr : Derivation}
    (h : run grammar src depth .type_parameters ctx pos = .hit v q tr) :
    v.span.start ≤ q ∧ q ≤ src.length := by
  cases depth with
  | zero => cases h
  | succ d =>
    change eval (owner := .type_parameters) src (run grammar src d) ctx pos
      (.tag _ (.map _ (.seq _ _))) = .hit v q tr at h
    rw [eval, ite_eq_left (by rfl), eval] at h
    split at h
    · contradiction
    rename_i hm
    cases h
    split at hm
    · contradiction
    rename_i h
    cases hm
    obtain ⟨k, _, _, hl, hr⟩ := seq_hit h
    obtain ⟨hs, _, _, hk⟩ := tok_bounds hl
    have hb := (eval_safe (run_safe grammar src d) _ ctx k hk _ _ _ hr).bounds
    exact ⟨Nat.le_trans (Nat.le_of_lt hs) hb.1, hb.2⟩

theorem arrow_head_bounds {src : Source} {depth pos q : Nat} {ctx : Context}
    {v : Initial.Delimited × Initial.Delimited × Token} {tr : Derivation}
    (h : eval src (run grammar src depth) ctx pos Initial.arrowHead = .hit v q tr) :
    v.1.span.start ≤ q ∧ v.2.2.span.start ≤ q ∧ v.2.2.span.stop = q ∧ q ≤ src.length := by
  unfold Initial.arrowHead Initial.arrowTypes tok at h
  rw [eval] at h
  split at h
  · contradiction
  obtain ⟨a, _, _, ht, hb⟩ := seq_hit h
  obtain ⟨b, tb, _, hr, hc⟩ := seq_hit hb
  rw [eval] at hr
  rw [eval, eval] at ht
  split at ht
  · contradiction
  rename_i hp
  split at ht
  · cases ht
    obtain ⟨hs, ha⟩ := type_parameters_bounds hp
    have hh := (run_safe grammar src depth .parameter_list ctx a ha _ b tb hr).bounds
    obtain ⟨hl, he, hq, hh'⟩ := tok_bounds hc
    exact ⟨Nat.le_trans hs (Nat.le_trans hh.1 (Nat.le_of_lt hq)), Nat.le_of_lt hl, he, hh'⟩
  · contradiction

end seedbed_typescript.parser.expression
