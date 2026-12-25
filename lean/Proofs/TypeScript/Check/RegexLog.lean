import Proofs.TypeScript.Check.RegexView
import Proofs.TypeScript.Parser.FullCheckBest
import Spec.TypeScript.Full.CheckRegex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.log

open Spec.TypeScript
open parser.full.check_stack
open view

def Fault.spec : Fault → Regex.Fault
  | .Expected => .expected
  | .Unexpected => .unexpected
  | .CountMinimum => .countMinimum
  | .CountOrder => .countOrder
  | .Repetition => .repetition
  | .UnknownFlag => .unknownFlag
  | .DuplicateFlag => .duplicateFlag
  | .ConflictingFlags => .conflictingFlags
  | .ToggleFlag => .toggleFlag
  | .EmptyModifiers => .emptyModifiers
  | .GroupName => .groupName
  | .DuplicateName => .duplicateName
  | .ReferenceSyntax => .referenceSyntax
  | .UnknownName => .unknownName
  | .UnknownIndex => .unknownIndex
  | .NoCapture => .noCapture
  | .ControlEscape => .controlEscape
  | .IdentityEscape => .identityEscape
  | .OctalEscape => .octalEscape
  | .ClassOctal => .classOctal
  | .ClassDecimal => .classDecimal
  | .LegacyUnicode => .legacyUnicode
  | .HexDigitExpected => .hexDigitExpected
  | .UnexpectedEnd => .unexpectedEnd
  | .EscapeScalar => .escapeScalar
  | .EscapeBrace => .escapeBrace
  | .Endpoint => .endpoint
  | .ReversedRange => .reversedRange
  | .StringComplement => .stringComplement
  | .MixedOperators => .mixedOperators
  | .SetOperand => .setOperand
  | .StringAtom => .stringAtom
  | .StringBrace => .stringBrace
  | .DoublePunctuator => .doublePunctuator
  | .NameMissing => .nameMissing
  | .NameInvalid => .nameInvalid
  | .ValueMissing => .valueMissing
  | .ValueInvalid => .valueInvalid
  | .LoneMissing => .loneMissing
  | .StringProperty => .stringProperty
  | .LoneInvalid => .loneInvalid
  | .PropertyMode => .propertyMode
  | .PropertyBraces => .propertyBraces

def rank (f : Regex.Fault) : Nat := 269 + Full.regexFaults.findIdx (· == f)

theorem rank_check (f : Regex.Fault) :
    Full.syntaxChecks[rank f]? = some (Full.regexRule f) := by
  cases f <;> rfl

def issueOf (x : Regex.Located) : Full.SyntaxIssue :=
  ⟨(Full.regexRule x.1).rule, (Full.regexRule x.1).alternative, x.2, rank x.1⟩

structure Seen where
  prev : Option Nat
  best : Full.Best

def Seen.add (s : Seen) (x : Regex.Located) : Seen :=
  if s.prev = some x.2.start then s
  else ⟨some x.2.start, Full.earlier s.best (some (issueOf x))⟩

def Seen.note (s : Seen) (v : Regex.View) (xs : List Regex.Issue) : Seen :=
  (xs.map (Regex.Issue.locate v)).foldl Seen.add s

@[simp]
theorem Seen.note_nil (s : Seen) (v : Regex.View) : s.note v [] = s := rfl

theorem Seen.note_append (s : Seen) (v : Regex.View) (xs ys : List Regex.Issue) :
    s.note v (xs ++ ys) = (s.note v xs).note v ys := by
  simp [Seen.note]

theorem Seen.note_cons (s : Seen) (v : Regex.View) (x : Regex.Issue) (xs : List Regex.Issue) :
    s.note v (x :: xs) = (s.note v [x]).note v xs := rfl

theorem Seen.distinct (s : Seen) (xs : List Regex.Located) :
    (xs.foldl Seen.add s).best = (Regex.distinctStarts s.prev xs).foldl
      (fun b x => Full.earlier b (some (issueOf x))) s.best := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Regex.distinctStarts]
    by_cases same : s.prev = some x.2.start
    · simp [Seen.add, same]
    · have other : ¬ some x.2.start = s.prev := fun h => same h.symm
      simp [Seen.add, same, other]

structure Tracks (log : Log) (s : Seen) : Prop where
  prev : log.prev.map (·.val) = s.prev
  best : Winner log.best s.best

theorem priority_spec (f : Fault) : priority f ⦃ r => r.val = rank f.spec ⦄ := by
  cases f <;> exact (WP.spec_ok _).mpr rfl

theorem repeated_spec (prev : Option Usize) (start : Usize) :
    repeated prev start ⦃ r => r = decide (prev.map (·.val) = some start.val) ⦄ := by
  cases prev with
  | none => simp [repeated]
  | some last => simp [repeated, UScalar.eq_equiv]

@[step]
theorem empty_spec : empty ⦃ r => Tracks r ⟨none, none⟩ ⦄ := by
  simpa [empty] using (⟨rfl, .none⟩ : Tracks ⟨none, none⟩ ⟨none, none⟩)

@[step]
theorem note_spec {log : Log} {s : Seen} (t : Tracks log s) (v : View) (f : Fault)
    (a b : Usize) :
    note log v f a b ⦃ r => Tracks r (s.note v.spec [⟨f.spec, a.val, b.val⟩]) ⦄ := by
  unfold note
  step as ⟨span, hs⟩
  step with repeated_spec as ⟨again, ha⟩
  have start : (v.spec.range a.val b.val).start = span.start.val := by rw [← hs]; rfl
  have one : s.note v.spec [⟨f.spec, a.val, b.val⟩] =
      s.add (f.spec, v.spec.range a.val b.val) := rfl
  rw [one, Seen.add, ← t.prev, start]
  by_cases same : log.prev.map (·.val) = some span.start.val
  · rw [ha]
    simpa [same] using t
  · rw [ha]
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte]
    step with priority_spec as ⟨p, hp⟩
    have hit : Winner (some ⟨p, span⟩) (some (issueOf (f.spec, v.spec.range a.val b.val))) := by
      refine .some ⟨hp, hs, ?_⟩
      rw [hp]
      simp only [Full.checkAlternatives, List.getElem?_map, rank_check]
      rfl
    step with parser.full.check_stack.earlier_spec t.best hit as ⟨best, hb⟩
    exact ⟨rfl, hb⟩

@[step]
theorem missing_spec {log : Log} {s : Seen} (t : Tracks log s) (v : View) (pos : Usize) :
    missing log v pos ⦃ r => Tracks r (s.note v.spec [.missing pos.val]) ⦄ :=
  note_spec t v .Expected pos pos

end seedbed_typescript.check.regex.log
