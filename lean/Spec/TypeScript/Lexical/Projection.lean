import Lean.Elab.Tactic.Basic
import Spec.TypeScript.Token

namespace Spec.TypeScript

open Lean in
private def enumLabels (decl : Name) : Elab.Tactic.TacticM Unit := do
  let info ← getConstInfoInduct decl
  Elab.Tactic.closeMainGoal `enumLabels (toExpr (info.ctors.map (·.getString!)))

private def goalNames : List String := by run_tac enumLabels ``Goal
private def tokenNames : List String := by run_tac enumLabels ``TokenKind
private def diagnosticNames : List String := by run_tac enumLabels ``DiagnosticKind

def Goal.name (goal : Goal) : String := goalNames[goal.ctorIdx]'(by cases goal <;> decide)
def TokenKind.name (kind : TokenKind) : String := tokenNames[kind.ctorIdx]'(by cases kind <;> decide)
def DiagnosticKind.name (kind : DiagnosticKind) : String :=
  diagnosticNames[kind.ctorIdx]'(by cases kind <;> decide)

def tokenKinds : List TokenKind := (List.range tokenNames.length).map TokenKind.ofNat

theorem tokenKinds_complete (kind : TokenKind) : kind ∈ tokenKinds :=
  List.mem_map.mpr ⟨kind.ctorIdx, List.mem_range.mpr (by cases kind <;> decide),
    TokenKind.ofNat_ctorIdx kind⟩

theorem tokenKinds_names : tokenKinds.map TokenKind.name = tokenNames := by decide +kernel

def Trivia.row (a : Trivia) : String :=
  let loc := s!"@{a.span.start}:{a.span.stop}"
  match a.kind with
  | .space => "space" ++ loc
  | .lineTerminator => "lineTerminator" ++ loc
  | .lineComment => "lineComment" ++ loc
  | .hashbang => "hashbang" ++ loc
  | .blockComment b => s!"blockComment{loc}:{b.toNat}"

def Token.row (t : Token) : String :=
  let trivia := String.intercalate "," (t.leading.map Trivia.row)
  s!"{t.kind.name}\t{t.span.start}\t{t.span.stop}\t{t.precedingLineBreak.toNat}\t{trivia}"

def ScanResult.row : ScanResult → String
  | .error d => s!"error\t{d.kind.name}\t{d.offset}"
  | .ok t => t.row

end Spec.TypeScript
