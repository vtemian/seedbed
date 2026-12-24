import Spec.TypeScript.Full.CheckPrivate
import Spec.TypeScript.Full.CheckModifierSteps

namespace Spec.TypeScript.Full.Privates

abbrev Answer := Option (Alternative .class_private × Span)

structure Entry where
  key : List Nat
  span : Span
  fixed : Bool
  kind : Kind

def member (k : Kind) : Bool :=
  k == .propertyDeclaration || (k == .methodDeclaration || k.accessor)

def entry (src : Source) (m : Node) : Option Entry :=
  if member m.kind then
    (m.atRole "name").bind fun name =>
      if name.kind == .privateIdentifier then
        (replayName src (name.span.start + 1) name.span.stop).map fun key =>
          ⟨key, name.span, m.hasModifier .staticKeyword, m.kind⟩
      else none
  else none

def conflict (prior next : Entry) : Bool :=
  prior.key == next.key && (prior.fixed != next.fixed || !compatiblePrivate prior.kind next.kind)

def earlier (src : Source) : List Node → Entry → Option Bool
  | [], _ => none
  | m :: before, next =>
    match entry src m with
    | some prior =>
      if conflict prior next then some (prior.fixed != next.fixed) else earlier src before next
    | none => earlier src before next

def report (crossed : Bool) (span : Span) : Answer :=
  if crossed then some (⟨"static_instance", by decide⟩, span)
  else some (⟨"duplicate", by decide⟩, span)

def scan (src : Source) : List Node → List Node → Answer
  | _, [] => none
  | before, m :: rest =>
    match (entry src m).bind fun next => (earlier src before next).map fun c => (c, next.span) with
    | some (crossed, span) => report crossed span
    | none => scan src (m :: before) rest

def seen (src : Source) (before : List Node) : List (List Nat × Bool × Kind) :=
  before.filterMap fun m => (entry src m).map fun e => (e.key, e.fixed, e.kind)

private theorem key_eq (src : Source) (m : Node) :
    privateMemberKey src m = (entry src m).map fun e => (e.key, e.span) := by
  rw [privateMemberKey, entry, member, ← Bool.or_assoc]
  cases m.kind == .propertyDeclaration || m.kind == .methodDeclaration || m.kind.accessor with
  | false => rfl
  | true =>
    cases m.atRole "name" with
    | none => rfl
    | some name =>
      simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
      cases name.kind == .privateIdentifier with
      | false => rfl
      | true => cases replayName src (name.span.start + 1) name.span.stop <;> rfl

theorem entry_facts {src : Source} {m : Node} {e : Entry} (h : entry src m = some e) :
    e.fixed = m.hasModifier .staticKeyword ∧ e.kind = m.kind := by
  rw [entry] at h
  split at h
  · obtain ⟨name, _, inner⟩ := Option.bind_eq_some_iff.mp h
    split at inner
    · obtain ⟨key, _, rfl⟩ := Option.map_eq_some_iff.mp inner
      exact ⟨rfl, rfl⟩
    · cases inner
  · cases h

private theorem find_eq (src : Source) (before : List Node) (next : Entry) :
    ((seen src before).find? fun (name, priorStatic, priorKind) =>
        name == next.key && (priorStatic != next.fixed || !compatiblePrivate priorKind next.kind)).map
      (fun p => p.2.1 != next.fixed) = earlier src before next := by
  induction before with
  | nil => rfl
  | cons m before ih =>
    rw [earlier, seen, List.filterMap_cons]
    cases entry src m with
    | none => exact ih
    | some prior =>
      simp only [Option.map_some, List.find?_cons]
      rw [← conflict]
      cases conflict prior next with
      | true => rfl
      | false => exact ih

private theorem scan_eq (src : Source) (before rest : List Node) :
    privateCollision src (seen src before) rest = scan src before rest := by
  induction rest generalizing before with
  | nil => rfl
  | cons m rest ih =>
    rw [privateCollision, scan, key_eq]
    cases found : entry src m with
    | none =>
      simp only [Option.map_none, Option.bind_none]
      rw [← ih, seen, seen, List.filterMap_cons, found]
      rfl
    | some next =>
      obtain ⟨fixed, kind⟩ := entry_facts found
      simp only [Option.map_some, Option.bind_some]
      rw [← find_eq, ← fixed, ← kind]
      cases (seen src before).find? _ with
      | none =>
        simp only [Option.map_none]
        rw [← ih, seen, seen, List.filterMap_cons, found]
        rfl
      | some hit =>
        obtain ⟨name, prior, k⟩ := hit
        simp only [Option.map_some, report]

theorem issue_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    privateIssue env ⟨n, path⟩ =
      if n.kind.classLike then scan env.src [] (n.childrenAt "members") else none := by
  rw [privateIssue, ← scan_eq]
  cases n.kind.classLike <;> rfl

end Spec.TypeScript.Full.Privates
