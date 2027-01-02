import Spec.CSS.Selector.AnbToken

namespace Spec.CSS.Selector

inductive Anb where
  | start | plus | afterN | offset | done | filter | invalid
  deriving DecidableEq, Repr

def anbComplete (a : Anb) : Bool := a == .afterN || a == .done

def afterTerm : NTerm → Anb
  | .plain => .afterN
  | .dash => .offset
  | .dashDigits => .done

def Anb.shift (a : Anb) (t : AnbToken) (allowFilter : Bool) : Anb :=
  match a, t with
  | .filter, _ => .invalid
  | _, .skip => a
  | .plus, .space => .invalid
  | _, .space => a
  | .start, .plus => .plus
  | .start, .parity | .start, .signed | .start, .unsigned => .done
  | .start, .scaled n | .start, .bare n | .plus, .bare n => afterTerm n
  | .afterN, .signed | .offset, .unsigned => .done
  | .afterN, .plus | .afterN, .minus => .offset
  | .afterN, .filter | .done, .filter => if allowFilter then .filter else .invalid
  | _, _ => .invalid

def anbStep (src : Source) (a : Anb) (t : Token) (allowFilter : Bool) : Anb :=
  a.shift (anbToken src t) allowFilter

theorem anb_filter_iff (a : Anb) (t : AnbToken) (allow : Bool) :
    a.shift t allow = .filter ↔ anbComplete a ∧ t = .filter ∧ allow := by
  cases a <;> cases t <;> simp [Anb.shift, anbComplete]
  all_goals first | (cases allow <;> decide) | (rename_i n; cases n <;> decide)

example : Anb.start.shift .plus false = .plus := by decide
example : Anb.plus.shift .space false = .invalid := by decide
example : Anb.plus.shift (.bare .dash) false = .offset := by decide
example : Anb.offset.shift .signed false = .invalid := by decide
example : Anb.afterN.shift .signed false = .done := by decide
example : Anb.done.shift .filter false = .invalid := by decide
example : Anb.done.shift .filter true = .filter := by decide

end Spec.CSS.Selector
