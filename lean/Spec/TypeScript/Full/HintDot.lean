import Spec.TypeScript.Full.HintProbe

namespace Spec.TypeScript.Full

def seenDot (pos : Nat) (prev : Bool) : List Token → Bool
  | [] => false
  | t :: ts => (prev && t.kind == .dot && t.span.start == pos) ||
    seenDot pos (t.kind == .kwImport) ts

theorem seenDot_import (pos : Nat) (t : Token) (ts : List Token) :
    seenDot pos (t.kind == .kwImport) ts = importDot pos (t :: ts) := by
  induction ts generalizing t with
  | nil => rfl
  | cons x xs ih => rw [seenDot, ih x, importDot]

theorem seenDot_eq (pos : Nat) (ts : List Token) :
    seenDot pos false ts = importDot pos ts := by
  cases ts with
  | nil => rfl
  | cons t ts => rw [seenDot, seenDot_import]; rfl

theorem hints_each {src : Source} {kind : FileKind} (first : List (FirstElement src kind))
    (seen : ImportHints) :
    first.foldl (fun h e => h.merge e.item.hints) seen = seen.merge (sourceHints first) := by
  induction first generalizing seen with
  | nil => cases seen; simp [sourceHints, ImportHints.merge]
  | cons a xs ih =>
    rw [List.foldl_cons, ih, ImportHints.merge_assoc]
    have left : ImportHints.merge {} a.item.hints = a.item.hints := by simp [ImportHints.merge]
    conv => rhs; arg 2; rw [sourceHints, List.foldl_cons, ih, left]

theorem hints_cons {src : Source} {kind : FileKind} (x : FirstElement src kind)
    (xs : List (FirstElement src kind)) :
    sourceHints (x :: xs) = x.item.hints.merge (sourceHints xs) := by
  rw [sourceHints, List.foldl_cons, hints_each]
  simp [ImportHints.merge]

theorem hint_direct_append (src : Source) (mode : Mode) (xs ys : List Node) :
    let fold := fun nodes : List Node =>
      nodes.foldl (fun h n => ImportHints.merge h (n.importHints src mode)) {}
    fold (xs ++ ys) = (fold xs).merge (fold ys) := by
  have aux (acc : ImportHints) :
      ys.foldl (fun h n => ImportHints.merge h (n.importHints src mode)) acc =
      acc.merge (ys.foldl (fun h n => ImportHints.merge h (n.importHints src mode)) {}) := by
    induction ys generalizing acc with
    | nil => cases acc; simp [ImportHints.merge]
    | cons n rest ih =>
      have left : ImportHints.merge {} (n.importHints src mode) = n.importHints src mode := by
        simp [ImportHints.merge]
      rw [List.foldl_cons, List.foldl_cons, left, ih (acc.merge (n.importHints src mode)), ImportHints.merge_assoc]
      rw [ih (n.importHints src mode)]
  dsimp only
  rw [List.foldl_append, aux]

end Spec.TypeScript.Full
