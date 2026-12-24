import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.OptionalChainRun
import Spec.TypeScript.Full.ChainMemberEval
import Spec.TypeScript.Full.IncrementalGrowth

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {extra : Rule → Bool} {call : Call Value} {ctx : Context}
  {d pos stop : Nat} {tr : Derivation} {a : Access}

private theorem stable_action {body : Body .optional_chain Access}
    (hit : Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos body = .hit a stop tr) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos body = .hit a stop tr := by
  rcases Read.eval_pendingStable src (Read.run_stable (incremental_unrestrict extra) src d) ctx pos body
    with ⟨_, eq⟩ | eq
  · rw [hit] at eq
    contradiction
  · rw [← eq, hit]

theorem optionalMember_progress (le : pos ≤ src.bytes.length)
    (hit : optionalAction src ctx (Read.run (incremental extra) src d) pos .member = .hit a stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  rw [← eval_chainMember (src := src)] at hit
  exact chainMember_progress le (stable_action hit)

theorem optionalTag_progress (le : pos ≤ src.bytes.length)
    (hit : optionalAction src ctx (Read.run (incremental extra) src d) pos .tagged = .hit a stop tr) :
    pos < stop ∧ stop ≤ src.bytes.length := by
  rw [← eval_chainTagged (src := src)] at hit
  have done := stable_action hit
  unfold chainTagged at done
  obtain ⟨_, _, choice, _⟩ := Doc.eval_tag_hit.mp done
  rw [Doc.eval] at choice
  split at choice
  · obtain ⟨_, _, _, _, _, ht, ha, _⟩ := genericTag_hit.mp choice
    have first := Read.run_progress grammar_checked rfl le ht
    have last := Read.run_progress grammar_checked rfl first.2 ha
    exact ⟨Nat.lt_trans first.1 last.1, last.2⟩
  · obtain ⟨_, ok, _⟩ := Doc.eval_map_hit.mp choice
    exact Read.run_progress grammar_checked rfl le ok

def bangsFrom (src : Read.Input) (ctx : Context) (call : Call Value) (xs : List Suffix)
    (pos fuel : Nat) : Reply (List Suffix) :=
  bindReply (gather (optionalBang src ctx) pos fuel) fun rest q =>
    optionalPush (xs ++ rest) (optionalAction src ctx call q .member)

variable {xs : List Suffix} {fuel : Nat} {t : Token}

theorem optionalBangs_start :
    optionalBangs src ctx call pos =
      prependReply {} (bangsFrom src ctx call [] pos (src.bytes.length - pos + 1)) := by
  simp only [optionalBangs, bangsFrom, List.nil_append]
  cases bindReply (gather (optionalBang src ctx) pos (src.bytes.length - pos + 1))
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
