import Spec.TypeScript.Token

namespace Spec.TypeScript.Initial

inductive SemicolonSite where
  | statement | doWhile | forHeader
  deriving DecidableEq, Repr

inductive Insertion where
  | eof | closeBrace | lineBreak | doWhile
  deriving DecidableEq, Repr

inductive Terminator where
  | written (span : Span)
  | inserted (pos : Nat) (reason : Insertion)
  deriving DecidableEq, Repr

def Terminator.stop : Terminator → Nat
  | .written s => s.stop
  | .inserted p _ => p

def insertion (site : SemicolonSite) (next : Token) : Option Insertion :=
  if next.kind = .semicolon ∨ site = .forHeader then none
  else if next.kind = .eof then some .eof
  else if next.kind = .rightBrace then some .closeBrace
  else if next.precedingLineBreak then some .lineBreak
  else if site = .doWhile then some .doWhile
  else none

def termination (site : SemicolonSite) (pos : Nat) (next : Token) : Option Terminator :=
  if next.kind = .semicolon then some (.written next.span)
  else (insertion site next).map (.inserted pos)

variable {site : SemicolonSite} {pos : Nat} {next : Token}

theorem written_iff {s : Span} :
    termination site pos next = some (.written s) ↔ next.kind = .semicolon ∧ next.span = s := by
  unfold termination
  split <;> simp_all

theorem inserted_iff {p : Nat} {reason : Insertion} :
    termination site pos next = some (.inserted p reason) ↔ pos = p ∧ insertion site next = some reason := by
  unfold termination
  split
  · next h => simp [insertion, h]
  · cases insertion site next <;> simp

theorem termination_statement_iff :
    (termination .statement pos next).isSome = true ↔
      next.kind = .semicolon ∨ next.kind = .rightBrace ∨ next.kind = .eof ∨
        next.precedingLineBreak = true := by
  simp [termination, insertion]
  split <;> grind

theorem termination_forHeader :
    termination .forHeader pos next = if next.kind = .semicolon then some (.written next.span) else none := by
  simp [termination, insertion]

theorem termination_doWhile : (termination .doWhile pos next).isSome = true := by
  simp [termination, insertion]
  split <;> grind

theorem termination_stop {result : Terminator} (h : termination site pos next = some result) :
    result.stop = if next.kind = .semicolon then next.span.stop else pos := by
  unfold termination at h
  split at h
  · next he => cases h; simp [Terminator.stop, he]
  · next he =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Terminator.stop, he]

end Spec.TypeScript.Initial
