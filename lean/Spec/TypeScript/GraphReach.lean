import Spec.TypeScript.Closed

namespace Spec.TypeScript.Initial.Graph

variable {Out : Rule → Type}

def EdgeTo (g : Grammar Out) (r s : Rule) : Prop :=
  ∃ (body : Grammar.body Out r) (info : Info r), g r = some body ∧
    inspect none [] body = .ok info ∧ ∃ e ∈ info.edges, e.target = .ref s

inductive Reach (g : Grammar Out) (start : Rule) : Rule → Prop where
  | root : Reach g start start
  | step {r s : Rule} : Reach g start r → EdgeTo g r s → Reach g start s

private def calls (g : Grammar Out) (r s : Rule) : Bool :=
  match describe g r with
  | .error _ => false
  | .ok info => (g r).isSome && info.edges.any fun e => decide (e.target = .ref s)

def checkAt (g : Grammar Out) (start : Rule) (keep : Rule → Bool)
    (parent : Rule → Rule) (depth : Rule → Nat) (r : Rule) : Bool :=
  if keep r = true then
    if r = start then true
    else keep (parent r) && (decide (depth (parent r) < depth r) && calls g (parent r) r)
  else true

variable {g : Grammar Out} {start r s : Rule} {keep : Rule → Bool}
  {parent : Rule → Rule} {depth : Rule → Nat}

private theorem calls_sound (h : calls g r s = true) : EdgeTo g r s := by
  rw [calls] at h
  split at h
  · contradiction
  next info hd =>
    obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨body, he⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨e, mem, target⟩ := List.any_eq_true.mp ha
    exact ⟨body, info, he, describe_ok he hd, e, mem, of_decide_eq_true target⟩

theorem EdgeTo.kept (edge : EdgeTo g r s) (h : closedAt g keep r = true) : keep s = true := by
  obtain ⟨body, info, hb, hi, e, mem, target⟩ := edge
  obtain ⟨b, i, hb', hi', all⟩ := closedAt_sound h
  rw [hb] at hb'
  cases hb'
  rw [hi] at hi'
  cases hi'
  exact all e mem s target

theorem Reach.kept (path : Reach g start r) (hc : closed g keep = true)
    (hs : keep start = true) : keep r = true := by
  induction path with
  | root => exact hs
  | step _ edge ih => exact edge.kept (closed_iff.mp hc _ ih)

theorem reach_of_checked (valid : ∀ t, checkAt g start keep parent depth t = true)
    (hr : keep r = true) : Reach g start r := by
  suffices ∀ n t, depth t = n → keep t = true → Reach g start t from this _ r rfl hr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hn ht
    by_cases root : t = start
    · subst t
      exact .root
    have h := valid t
    rw [checkAt, ite_eq_left ht, ite_eq_right root] at h
    obtain ⟨hp, rest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hlt, edge⟩ := Bool.and_eq_true_iff.mp rest
    have smaller : depth (parent t) < n := hn ▸ of_decide_eq_true hlt
    exact .step (ih _ smaller (parent t) rfl hp) (calls_sound edge)

theorem reach_iff (hc : closed g keep = true) (hs : keep start = true)
    (valid : ∀ t, checkAt g start keep parent depth t = true) :
    Reach g start r ↔ keep r = true :=
  ⟨fun path => path.kept hc hs, reach_of_checked valid⟩

end Spec.TypeScript.Initial.Graph
