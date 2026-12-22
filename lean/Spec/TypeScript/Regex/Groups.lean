import Spec.TypeScript.Regex.Flags
import Spec.TypeScript.Regex.Name

namespace Spec.TypeScript.Regex

abbrev Name := List Nat

structure Reference (α : Type) where
  key : α
  start : Nat
  stop : Nat
  deriving Repr

structure Frame where
  scope : List Name
  quantifiable : Bool
  deriving Repr

structure Groups where
  count : Nat := 0
  names : List Name := []
  scope : List Name := []
  stack : List Frame := []
  named : List (Reference Name) := []
  decimal : List (Reference Nat) := []
  deriving Repr

def Groups.branch (g : Groups) : Groups := {g with scope := []}

def Groups.enter (g : Groups) (quantifiable : Bool) : Groups :=
  {g.branch with stack := ⟨g.scope, quantifiable⟩ :: g.stack}

def Groups.leave (g : Groups) : Option (Groups × Bool) := do
  let frame :: rest := g.stack | none
  return ({g with scope := frame.scope, stack := rest}, frame.quantifiable)

private def namedGroup (v : View) (g : Groups) (start : Nat) : Read Groups :=
  let name := groupName v start
  let endName := v.expectCode 62 name.next
  let seen := g.scope.contains name.value || g.stack.any (·.scope.contains name.value)
  let collision := if seen then [Issue.mk .duplicateName start name.next] else []
  let outer := if seen || name.value.isEmpty then g
    else {g with names := name.value :: g.names, scope := name.value :: g.scope}
  ⟨outer.enter true, endName.next, name.issues ++ collision ++ endName.issues⟩

def openGroup (ctx : Context) (g : Groups) (pos : Nat) : Read Groups :=
  let v := ctx.input
  let capture := {g with count := g.count + 1}
  if v.code (pos + 1) != 63 then ⟨capture.enter true, pos + 1, []⟩
  else
    match v.code (pos + 2) with
    | 61 | 33 => ⟨g.enter (!ctx.mode.wide), pos + 3, []⟩
    | 60 =>
      match v.code (pos + 3) with
      | 61 | 33 => ⟨g.enter false, pos + 4, []⟩
      | _ => namedGroup v capture (pos + 3)
    | _ =>
      let r := modifiers v (pos + 2)
      ⟨g.enter true, r.next, r.issues⟩

def namedReference (ctx : Context) (g : Groups) (pos : Nat) : Read Groups :=
  let v := ctx.input
  if v.code (pos + 2) != 60 then
    let bad := if ctx.mode.wide || ctx.named then [Issue.mk .referenceSyntax pos (pos + 2)] else []
    ⟨g, pos + 2, bad⟩
  else
    let name := groupName v (pos + 3)
    let stop := v.expectCode 62 name.next
    let next := if name.value.isEmpty then g
      else {g with named := ⟨name.value, pos + 3, name.next⟩ :: g.named}
    ⟨next, stop.next, name.issues ++ stop.issues⟩

def decimalReference (v : View) (g : Groups) (pos : Nat) : Read Groups :=
  let stop := v.skip Initial.digit (pos + 1)
  let digits := v.slice (pos + 1) stop
  let value := digits.foldl (fun n c => min (v.size + 1) (n * 10 + (c - 48))) 0
  ⟨{g with decimal := ⟨value, pos + 1, stop⟩ :: g.decimal}, stop, []⟩

def Groups.resolve (g : Groups) : List Issue :=
  let named := g.named.reverse.filterMap fun r =>
    if g.names.contains r.key then none else some (Issue.mk .unknownName r.start r.stop)
  let fault := if g.count == 0 then Fault.noCapture else .unknownIndex
  let decimal := g.decimal.reverse.filterMap fun r =>
    if r.key ≤ g.count then none else some (Issue.mk fault r.start r.stop)
  named ++ decimal

theorem Groups.resolve_empty (g : Groups) :
    g.resolve = [] ↔ (∀ r ∈ g.named, r.key ∈ g.names) ∧ (∀ r ∈ g.decimal, r.key ≤ g.count) := by
  simp [resolve, ite_eq_iff]

theorem Groups.leave_enter (g : Groups) (b : Bool) :
    (g.enter b).leave = some (g, b) := by
  cases g
  rfl

private def sample (s : String) (g : Groups := {}) : Read Groups :=
  openGroup (.ascii s) g 0

example : (sample "(?<x>").value.names = [[120]] := by decide +kernel
example : (sample "(?<x>" (sample "(?<x>").value).issues =
    [⟨.duplicateName, 3, 4⟩] := by decide +kernel
example : (sample "(?<x>" {names := [[120]]}).issues = [] := by decide +kernel
example : (sample "(?i:").value.count = 0 := by decide +kernel
example : (namedReference (.ascii "\\k<x>") {} 0).value.resolve =
    [⟨.unknownName, 3, 4⟩] := by decide +kernel
example : (decimalReference (Context.ascii "\\2").input {count := 1} 0).value.resolve =
    [⟨.unknownIndex, 1, 2⟩] := by decide +kernel
example : (sample "(" (decimalReference (Context.ascii "\\1").input {} 0).value).value.resolve =
    [] := by decide +kernel

end Spec.TypeScript.Regex
