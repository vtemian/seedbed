import Spec.TypeScript.Full.OptionalChainRun
import Spec.TypeScript.Full.ChainMemberEval
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {extra : Rule → Bool} {call : Call Value} {ctx : Context}
  {d pos stop : Nat} {tr : Derivation} {a : Access}

private theorem stable_action {body : Body .optional_chain Access}
    (hit : eval src (run (incremental extra) src d) ctx pos body = .hit a stop tr) :
    eval src (run grammar src d) ctx pos body = .hit a stop tr := by
  rcases eval_pendingStable src ((incremental_unrestrict extra).run_stable src d) ctx pos body
    with ⟨_, eq⟩ | eq
  · rw [hit] at eq
    contradiction
  · rw [← eq, hit]

theorem optionalMember_progress (le : pos ≤ src.length)
    (hit : optionalAction src ctx (run (incremental extra) src d) pos .member = .hit a stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  rw [← eval_chainMember] at hit
  exact chainMember_progress le (stable_action hit)

theorem optionalTag_progress (le : pos ≤ src.length)
    (hit : optionalAction src ctx (run (incremental extra) src d) pos .tagged = .hit a stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  rw [← eval_chainTagged] at hit
  have done := stable_action hit
  unfold chainTagged at done
  obtain ⟨_, _, choice, _⟩ := eval_tag_hit.mp done
  rw [eval] at choice
  split at choice
  · obtain ⟨_, _, _, _, _, ht, ha, _⟩ := genericTag_hit.mp choice
    have first := Ranks.run_progress grammar_checked rfl le ht
    have last := Ranks.run_progress grammar_checked rfl first.2 ha
    exact ⟨Nat.lt_trans first.1 last.1, last.2⟩
  · obtain ⟨_, ok, _⟩ := eval_map_hit.mp choice
    exact Ranks.run_progress grammar_checked rfl le ok

def bangsFrom (src : Source) (ctx : Context) (call : Call Value) (xs : List Suffix)
    (pos fuel : Nat) : Reply (List Suffix) :=
  bindReply (gather (optionalBang src ctx) pos fuel) fun rest q =>
    optionalPush (xs ++ rest) (optionalAction src ctx call q .member)

variable {xs : List Suffix} {fuel : Nat} {t : Token}

theorem optionalBangs_start :
    optionalBangs src ctx call pos =
      prependReply {} (bangsFrom src ctx call [] pos (src.length - pos + 1)) := by
  simp only [optionalBangs, bangsFrom, List.nil_append]
  cases bindReply (gather (optionalBang src ctx) pos (src.length - pos + 1))
    (fun rest q => optionalPush rest (optionalAction src ctx call q .member)) <;>
      simp [prependReply, Derivation.append]

theorem bangsFrom_stop (miss : optionalBang src ctx pos = .fail .miss) :
    bangsFrom src ctx call xs pos (fuel + 1) =
      optionalPush xs (optionalAction src ctx call pos .member) := by
  rw [bangsFrom, gather, miss]
  simp [bindReply_pure]

theorem bangsFrom_next (hit : optionalBang src ctx pos = .hit ⟨.nonNull, stop⟩ stop tr)
    (lt : pos < stop) :
    bangsFrom src ctx call xs pos (fuel + 1) =
      prependReply tr (bangsFrom src ctx call (xs ++ [⟨.nonNull, stop⟩]) stop fuel) := by
  rw [bangsFrom, gather, hit, bangsFrom]
  simp only [ite_eq_right (Nat.not_le.mpr lt)]
  cases gather (optionalBang src ctx) stop fuel with
  | fail => rfl
  | hit rest q =>
    simp only [bindReply, List.append_assoc, List.singleton_append]
    cases optionalPush (xs ++ ⟨.nonNull, stop⟩ :: rest) (optionalAction src ctx call q .member) <;>
      simp [prependReply, Derivation.append]

end Spec.TypeScript.Full
