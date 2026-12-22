import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

private theorem chainChoice_hit {src : Source} {pos stop : Nat} {ctx : Context} {v : Access}
    {call : Call Value} {tr : Derivation} {a b : Body .optional_chain Access}
    (hit : eval src call ctx pos (.choice a b) = .hit v stop tr) :
    eval src call ctx pos a = .hit v stop tr ∨ eval src call ctx pos b = .hit v stop tr := by
  rw [eval] at hit
  split at hit
  · exact .inr hit
  · exact .inl hit

theorem chainMember_progress {src : Source} {d pos stop : Nat} {ctx : Context} {v : Access}
    {tr : Derivation} (hp : pos ≤ src.length)
    (hit : eval src (run grammar src d) ctx pos chainMember = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  rcases chainChoice_hit hit with call | rest
  · obtain ⟨_, _, h, _⟩ := eval_tag_hit.mp call
    obtain ⟨_, ha, _⟩ := eval_map_hit.mp h
    exact Ranks.run_progress grammar_checked rfl hp ha
  rcases chainChoice_hit rest with element | property
  · obtain ⟨_, _, h, _⟩ := eval_tag_hit.mp element
    obtain ⟨⟨_, _⟩, he, _⟩ := eval_map_hit.mp h
    obtain ⟨q, _, _, hg, hr, _⟩ := eval_seq_hit.mp he
    have eq : q = pos := by
      simp only [eval] at hg
      split at hg <;> cases hg
      rfl
    subst q
    exact Ranks.run_progress grammar_checked rfl hp hr
  obtain ⟨_, _, h, _⟩ := eval_tag_hit.mp property
  obtain ⟨⟨_, _⟩, hm, _⟩ := eval_map_hit.mp h
  obtain ⟨_, _, _, ht, hn, _⟩ := eval_seq_hit.mp hm
  obtain ⟨hs, hk, rfl, _⟩ := normalToken_hit ht
  have bounds := scan_progress hs (by simp [hk])
  obtain ⟨⟨_, _⟩, hc, _⟩ := eval_map_hit.mp hn
  obtain ⟨_, _, _, hh, hr, _⟩ := eval_seq_hit.mp (eval_validate_hit.mp hc).1
  rw [eval_here] at hh
  cases hh
  obtain ⟨⟨_, _⟩, hx, _⟩ := eval_map_hit.mp hr
  obtain ⟨_, _, _, hv, ha, _⟩ := eval_seq_hit.mp hx
  obtain ⟨_, rfl, _⟩ := peek_hit_iff.mp (eval_validate_hit.mp hv).1
  have endPos := Ranks.run_progress grammar_checked rfl bounds.2 (eval_cut_hit.mp ha)
  exact ⟨Nat.lt_trans bounds.1 endPos.1, endPos.2⟩

end Spec.TypeScript.Full
