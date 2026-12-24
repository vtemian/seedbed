import Spec.TypeScript.Full.Checked

namespace Spec.TypeScript.Full

private def registeredAt (r : Rule) : Bool :=
  if Initial.resultKind r = .check then
    r.choices.all fun a => decide ((r, a.val) ∈ checkAlternatives)
  else true

private theorem registered (r : Rule) : registeredAt r = true := by
  cases r <;> decide +kernel

theorem checkAlternatives_complete (r : Rule) (a : Alternative r)
    (h : Initial.resultKind r = .check) : (r, a.val) ∈ checkAlternatives := by
  have hr := registered r
  rw [registeredAt, ite_eq_left h] at hr
  exact of_decide_eq_true (List.all_eq_true.mp hr a (Rule.complete r a))

theorem checkAlternatives_exact (r : Rule) (a : Alternative r) :
    (r, a.val) ∈ checkAlternatives ↔ Initial.resultKind r = .check := by
  constructor
  · intro h
    obtain ⟨c, _, eq⟩ := List.mem_map.mp h
    have e : c.rule = r := congrArg Prod.fst eq
    exact e ▸ c.checkKind
  · exact checkAlternatives_complete r a

theorem checkAlternatives_witness (r : Rule) (a : Alternative r)
    (h : Initial.resultKind r = .check) :
    ∃ c ∈ syntaxChecks, c.rule = r ∧ c.alternative.val = a.val := by
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp (checkAlternatives_complete r a h)
  exact ⟨c, hc, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

theorem checkAlternatives_size : syntaxChecks.length = 334 := by decide +kernel

end Spec.TypeScript.Full
