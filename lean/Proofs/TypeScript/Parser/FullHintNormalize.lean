import Proofs.TypeScript.Parser.FullHintObserved
open Aeneas Aeneas.Std Result

namespace Spec.TypeScript

namespace Full.HintReport

def atom (x : Token) : HintReport := bare [x]

@[simp] theorem bare_nil : bare [] = empty := rfl

@[simp] theorem bare_cons (x : Token) (xs : List Token) :
    bare (x :: xs) = atom x ++ bare xs := rfl

@[simp] theorem bare_append (xs ys : List Token) : bare (xs ++ ys) = bare xs ++ bare ys := rfl

end Full.HintReport

namespace Initial.Derivation

@[simp] theorem observed_bare (tokens : List Token) :
    observed ⟨tokens, []⟩ = Full.HintReport.bare tokens := rfl

@[simp] theorem observed_token (t : Token) (tokens : List Token) (marks : List Mark) :
    observed ⟨t :: tokens, marks⟩ =
      Full.HintReport.atom t ++ observed ⟨tokens, marks⟩ :=
  observed_append ⟨[t], []⟩ ⟨tokens, marks⟩

theorem observed_prepend (xs ys : List Token) (ms : List Mark) :
    observed ⟨xs ++ ys, ms⟩ = Full.HintReport.bare xs ++ observed ⟨ys, ms⟩ :=
  observed_append ⟨xs, []⟩ ⟨ys, ms⟩

@[simp] theorem observed_join (xs ys : List Token) (ms ns : List Mark) :
    observed ⟨xs ++ ys, ms ++ ns⟩ = observed ⟨xs, ms⟩ ++ observed ⟨ys, ns⟩ :=
  observed_append ⟨xs, ms⟩ ⟨ys, ns⟩

@[simp] theorem observed_clear (tokens : List Token) (marks : List Mark) (owner : Rule)
    (label : String) (start stop : Nat) (left : owner ≠ .left_hand_side)
    (imported : owner ≠ .import_type) :
    observed ⟨tokens, ⟨owner, label, start, stop⟩ :: marks⟩ = observed ⟨tokens, marks⟩ :=
  observed_quiet ⟨tokens, marks⟩ owner label start stop left imported

theorem observed_suffix (d : Derivation) (owner : Rule) (label : String) (start stop : Nat)
    (left : owner ≠ .left_hand_side) (imported : owner ≠ .import_type) :
    observed { d with marks := d.marks ++ [⟨owner, label, start, stop⟩] } = d.observed := by
  have eq := observed_append d ⟨[], [⟨owner, label, start, stop⟩]⟩
  rw [observed_clear _ _ _ _ _ _ left imported, observed_empty, Full.HintReport.append_empty] at eq
  simpa only [append, List.append_nil] using eq

theorem observed_eq_of_quiet {tokens : List Token} {marks : List Mark}
    (clear : ∀ m ∈ marks, m.rule ≠ .left_hand_side ∧ m.rule ≠ .import_type) :
    observed ⟨tokens, marks⟩ = Full.HintReport.bare tokens := by
  induction marks with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨left, imported⟩ := clear m (List.mem_cons_self ..)
    cases m
    rw [observed_clear _ _ _ _ _ _ left imported]
    exact ih fun x hx => clear x (List.mem_cons_of_mem _ hx)

end Initial.Derivation

end Spec.TypeScript

namespace seedbed_typescript.trace

open Spec.TypeScript

def blank (t : token.Token) : Slot := ⟨t, false, false, false⟩

@[simp] theorem blank_eq (t : token.Token) : blank t = ⟨t, false, false, false⟩ := rfl

@[simp] theorem view_blank (xs : List Slot) (t : token.Token) :
    view (xs ++ [⟨t, false, false, false⟩]) =
      view xs ++ Full.HintReport.atom (specToken t) := by
  rw [view_push _ _ rfl]
  rfl

@[simp] theorem view_two (xs : List Slot) (a b : token.Token) :
    view (xs ++ [⟨a, false, false, false⟩, ⟨b, false, false, false⟩]) =
      view xs ++ Full.HintReport.atom (specToken a) ++ Full.HintReport.atom (specToken b) := by
  rw [show xs ++ [⟨a, false, false, false⟩, ⟨b, false, false, false⟩] =
      (xs ++ [⟨a, false, false, false⟩]) ++ [⟨b, false, false, false⟩] by simp]
  rw [view_blank, view_blank, View.assoc]

@[simp] theorem view_three (xs : List Slot) (a b c : token.Token) :
    view (xs ++ [⟨a, false, false, false⟩, ⟨b, false, false, false⟩, ⟨c, false, false, false⟩]) =
      view xs ++ Full.HintReport.atom (specToken a) ++ Full.HintReport.atom (specToken b) ++
        Full.HintReport.atom (specToken c) := by
  rw [show xs ++ [⟨a, false, false, false⟩, ⟨b, false, false, false⟩, ⟨c, false, false, false⟩] =
      (xs ++ [⟨a, false, false, false⟩, ⟨b, false, false, false⟩]) ++ [⟨c, false, false, false⟩]
      by simp]
  rw [view_blank, view_two, View.assoc, Full.HintReport.assoc]

@[simp] theorem view_blanks (xs : List Slot) (ts : List token.Token) :
    view (xs ++ ts.map blank) = view xs ++ Full.HintReport.bare (ts.map specToken) := by
  induction ts generalizing xs with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, ← List.singleton_append, ← List.append_assoc, ih]
    simp

end seedbed_typescript.trace
