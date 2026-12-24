import Spec.TypeScript.Full.CheckPredicateWalk
import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.Predicate

abbrev Answer := ChoiceAnswer .predicate_check

inductive State where
  | looking (bound : Bool)
  | clear
  | rest (start : Span) (same : Bool)

def stop (s : Span) : State → Answer
  | .clear => none
  | .rest _ last => if last then some (⟨"rest", by decide⟩, s) else none
  | .looking true => some (⟨"binding", by decide⟩, s)
  | .looking false => some (⟨"missing", by decide⟩, s)

def direct (src : Source) (key : List Nat) (p : Node) : Bool :=
  (p.atRole "name").any fun name => name.decodedName src == some key

def advance (src : Source) (key : List Nat) (st : State) (p : Node) : State :=
  match st with
  | .looking bound =>
    if direct src key p then
      if p.hasRole "dotDotDotToken" then .rest p.span true else .clear
    else .looking (bound || bindsElement src key p)
  | .rest span _ => .rest span (p.span == span)
  | .clear => .clear

def resolve (src : Source) (key : List Nat) (s : Span) (st : State) (xs : List Node) : Answer :=
  match st with
  | .looking bound =>
    match xs.find? (direct src key) with
    | some p =>
      if p.hasRole "dotDotDotToken" && xs.getLast?.any (·.span == p.span) then
        some (⟨"rest", by decide⟩, s)
      else none
    | none => stop s (.looking (bound || xs.any (bindsElement src key)))
  | .rest span last =>
    stop s (.rest span ((xs.getLast?.map (·.span == span)).getD last))
  | .clear => none

theorem nil (src : Source) (key : List Nat) (s : Span) (st : State) :
    resolve src key s st [] = stop s st := by
  cases st with
  | looking b => cases b <;> rfl
  | rest | clear => rfl

private theorem last (n : Node) (xs : List Node) (s : Span) :
    (n :: xs).getLast?.any (·.span == s) =
      (xs.getLast?.map (·.span == s)).getD (n.span == s) := by
  cases h : xs.getLast? <;> simp [List.getLast?_cons, h]

theorem cons (src : Source) (key : List Nat) (s : Span) (st : State) (p : Node) (xs : List Node) :
    resolve src key s st (p :: xs) = resolve src key s (advance src key st p) xs := by
  cases st with
  | clear => rfl
  | rest span old =>
    simp only [resolve, advance]
    have same : ((p :: xs).getLast?.map (·.span == span)).getD old =
        (p :: xs).getLast?.any (·.span == span) := by
      cases h : xs.getLast? <;> simp [List.getLast?_cons, h]
    rw [same, last]
  | looking bound =>
    simp only [resolve, advance, List.find?_cons]
    cases direct src key p with
    | true =>
      simp only [↓reduceIte, last, beq_self_eq_true]
      cases p.hasRole "dotDotDotToken" <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.or_assoc]
      cases h : xs.find? (direct src key) with
      | none => rfl
      | some q =>
        have same : (p :: xs).getLast? = xs.getLast? := by
          cases xs with
          | nil => contradiction
          | cons a xs =>
            cases e : xs.getLast? <;> simp [List.getLast?_cons, e]
        rw [same]

def subject (src : Source) (owner n : Node) : Answer := do
  let subject ← n.atRole "parameterName"
  let key ← subject.decodedName src
  resolve src key subject.span (.looking false) (owner.childrenAt "parameters")

def atParent (src : Source) (n : Node) (a : Ancestor) : Answer :=
  if a.role != "type" || !predicateOwner a.parent.kind then
    some (⟨"placement", by decide⟩, n.span)
  else subject src a.parent n

theorem classifier (env : CheckEnv) (n : Node) (path : List Ancestor) :
    predicateIssue env ⟨n, path⟩ =
      if n.kind == .typePredicate then path.head?.bind (atParent env.src n)
      else none := by
  simp only [predicateIssue]
  cases n.kind == .typePredicate with
  | false => rfl
  | true =>
    cases path.head? with
    | none => rfl
    | some a =>
      simp only [Option.bind_eq_bind, Option.bind_some, atParent, subject, ↓reduceIte,
        show (guard True : Option Unit) = some () from rfl]
      cases a.role != "type" || !predicateOwner a.parent.kind with
      | true => rfl
      | false =>
        cases n.atRole "parameterName" with
        | none => rfl
        | some subj =>
          simp only [Option.bind_some]
          cases subj.decodedName env.src with
          | none => rfl
          | some key =>
            let ps := a.parent.childrenAt "parameters"
            change (do
              if let some p := ps.find? (direct env.src key) then
                guard (p.hasRole "dotDotDotToken" && ps.getLast?.any (·.span == p.span))
                return (⟨"rest", by decide⟩, subj.span)
              if ps.any (bindsElement env.src key) then
                return (⟨"binding", by decide⟩, subj.span)
              return (⟨"missing", by decide⟩, subj.span)) =
                resolve env.src key subj.span (.looking false) ps
            rw [resolve]
            cases ps.find? (direct env.src key) with
            | none => cases ps.any (bindsElement env.src key) <;> rfl
            | some p =>
              dsimp only
              cases p.hasRole "dotDotDotToken" && ps.getLast?.any (·.span == p.span) <;> rfl

end Spec.TypeScript.Full.Predicate
