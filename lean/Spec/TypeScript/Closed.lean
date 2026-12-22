import Spec.TypeScript.Graph

namespace Spec.TypeScript.Initial.Graph

variable {Out : Rule → Type} {g : Grammar Out} {keep : Rule → Bool} {r : Rule}

def Target.inside (keep : Rule → Bool) : Target → Bool
  | .ref s => keep s
  | .numberAhead | .stringAhead | .malformedToken | .peek _ | .tok _ _ | .name _ _ => true

def closedAt (g : Grammar Out) (keep : Rule → Bool) (r : Rule) : Bool :=
  match describe g r with
  | .error _ => false
  | .ok info => (g r).isSome && info.edges.all fun e => e.target.inside keep

def closed (g : Grammar Out) (keep : Rule → Bool) : Bool :=
  allRules.all fun r => !keep r || closedAt g keep r

theorem closed_iff : closed g keep = true ↔ ∀ r, keep r = true → closedAt g keep r = true := by
  rw [closed, List.all_eq_true]
  constructor
  · intro h s hs
    simpa [hs] using h s (rules_complete s)
  · intro h s _
    cases hs : keep s with
    | false => rfl
    | true => simp [h s hs]

theorem describe_ok {body : Grammar.body Out r} {info : Info r}
    (hb : g r = some body) (h : describe g r = .ok info) :
    inspect none [] body = .ok info := by
  rw [describe, hb] at h
  dsimp only at h
  cases hi : inspect none [] body with
  | error => rw [hi] at h; contradiction
  | ok found =>
    rw [hi] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> cases h <;> rfl

theorem closedAt_sound (h : closedAt g keep r = true) :
    ∃ (body : Grammar.body Out r) (info : Info r), g r = some body ∧ inspect none [] body = .ok info ∧
      ∀ e ∈ info.edges, ∀ s, e.target = .ref s → keep s = true := by
  rw [closedAt] at h
  split at h
  · contradiction
  next info hd =>
    obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨body, he⟩ := Option.isSome_iff_exists.mp hb
    refine ⟨body, info, he, describe_ok he hd, ?_⟩
    intro e mem s hs
    have hc := List.all_eq_true.mp ha e mem
    rw [hs] at hc
    exact hc

end Spec.TypeScript.Initial.Graph
