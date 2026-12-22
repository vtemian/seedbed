import Spec.TypeScript.Regex.Groups
import Spec.TypeScript.Regex.Quantifier
import Spec.TypeScript.Regex.Ranges
import Spec.TypeScript.Regex.Set

namespace Spec.TypeScript.Regex

structure State where
  groups : Groups := {}
  available : Bool := false
  deriving Repr

private def groupStep (r : Read Groups) (available : Bool) : Read State :=
  ⟨⟨r.value, available⟩, r.next, r.issues⟩

private def advance {α} (g : Groups) (r : Read α) : Read State :=
  ⟨⟨g, true⟩, r.next, r.issues⟩

private def escapeStep (ctx : Context) (g : Groups) (pos : Nat) : Read State :=
  let v := ctx.input
  let c := v.code (pos + 1)
  if c == 98 || c == 66 then ⟨⟨g, false⟩, pos + 2, []⟩
  else if c == 107 then groupStep (namedReference ctx g pos) true
  else if c == 113 && ctx.mode == .sets then
    ⟨⟨g, true⟩, pos + 2, [⟨.stringAtom, pos, pos + 2⟩]⟩
  else if let some p := classEscape ctx pos then advance g p
  else if 49 ≤ c && c ≤ 57 then groupStep (decimalReference v g pos) true
  else advance g (characterEscape ctx pos true)

private def term (ctx : Context) (st : State) (pos : Nat) : Read State :=
  let g := st.groups
  match ctx.input.code pos with
  | 124 => ⟨⟨g.branch, false⟩, pos + 1, []⟩
  | 94 | 36 => ⟨⟨g, false⟩, pos + 1, []⟩
  | 92 => escapeStep ctx g pos
  | 40 => groupStep (openGroup ctx g pos) false
  | 41 =>
    match g.leave with
    | some (outer, ok) => ⟨⟨outer, ok⟩, pos + 1, []⟩
    | none => ⟨⟨g, true⟩, pos + 1, [⟨.unexpected, pos, pos + 1⟩]⟩
  | 123 | 42 | 43 | 63 =>
    let q := quantifier ctx pos st.available
    ⟨⟨g, q.value⟩, q.next, q.issues⟩
  | 91 =>
    if ctx.mode == .sets then advance g (classSet ctx pos)
    else advance g (classRanges ctx pos)
  | 93 | 125 =>
    let issues := if ctx.mode.wide then [Issue.mk .unexpected pos (pos + 1)] else []
    ⟨⟨g, true⟩, pos + 1, issues⟩
  | _ => advance g (ctx.sourcePoint pos)

def step (ctx : Context) (st : State) (pos : Nat) : Read State :=
  let r := term ctx st pos
  {r with next := min ctx.input.size (max (pos + 1) r.next)}

theorem step_progress (ctx : Context) (st : State) {pos : Nat} (h : pos < ctx.input.size) :
    pos < (step ctx st pos).next ∧ (step ctx st pos).next ≤ ctx.input.size :=
  ⟨Nat.le_min.mpr ⟨h, Nat.le_max_left _ _⟩, Nat.min_le_left _ _⟩

def disjunction (ctx : Context) (st : State) (pos : Nat) : Read Groups :=
  if _h : pos < ctx.input.size then
    let r := step ctx st pos
    let rest := disjunction ctx r.value r.next
    {rest with issues := r.issues ++ rest.issues}
  else ⟨st.groups, pos, List.replicate st.groups.stack.length (.missing pos)⟩
termination_by ctx.input.size - pos
decreasing_by exact Nat.sub_lt_sub_left _h (step_progress ctx st _h).1

theorem disjunction_stop (ctx : Context) (st : State) {pos : Nat} (h : pos ≤ ctx.input.size) :
    (disjunction ctx st pos).next = ctx.input.size := by
  rw [disjunction.eq_def]
  split
  next hp =>
    exact disjunction_stop ctx (step ctx st pos).value (step_progress ctx st hp).2
  next hp => exact Nat.le_antisymm h (Nat.le_of_not_lt hp)
termination_by ctx.input.size - pos
decreasing_by
  apply Nat.sub_lt_sub_left
  · assumption
  · exact (step_progress ctx st (by assumption)).1

def pattern (v : View) (mode : Mode) : List Issue :=
  let result := disjunction ⟨v, mode, hasNamedCapture v⟩ {} 0
  result.issues ++ result.value.resolve

private def sample (s : String) (m : Mode := .unicode) : List Issue :=
  pattern (Context.ascii s).input m

example : sample "||a|" = [] := by decide +kernel
example : sample "(?=x)*" .legacy = [] := by decide +kernel
example : sample "(?=x)*" = [⟨.repetition, 5, 6⟩] := by decide +kernel
example : sample "(?<=x)+" .legacy = [⟨.repetition, 6, 7⟩] := by decide +kernel
example : sample "(?i:ab|c)*?" = [] := by decide +kernel
example : sample "\\b?" = [⟨.repetition, 2, 3⟩] := by decide +kernel
example : sample "\\2(a)(b)" = [] := by decide +kernel
example : sample "\\k<x>(?<x>a)" = [] := by decide +kernel
example : sample "(?<x>a)|(?<x>b)" = [] := by decide +kernel
example : sample "(?<x>a)(?<x>b)" = [⟨.duplicateName, 10, 11⟩] := by decide +kernel
example : sample "((" = [.missing 2, .missing 2] := by decide +kernel
example : sample "a{3,2}" = [⟨.countOrder, 2, 5⟩] := by decide +kernel
example : sample "[\\p{Letter}&&\\p{ASCII}]" .sets = [] := by decide +kernel

end Spec.TypeScript.Regex
