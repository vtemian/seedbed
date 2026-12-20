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
  let row := s!"{t.kind.name}\t{t.span.start}\t{t.span.stop}\t{t.precedingLineBreak.toNat}\t{trivia}"
  if t.flags.fixed || t.flags.braced then s!"{row}\t{t.flags.fixed.toNat}\t{t.flags.braced.toNat}"
  else row

def ScanResult.row : ScanResult → String
  | .error d => s!"error\t{d.kind.name}\t{d.offset}"
  | .ok t => t.row

example : Token.row ⟨.kwIf, ⟨1, 8⟩, [⟨.space, ⟨0, 1⟩⟩], .normal, ⟨true, false⟩⟩ =
    "kwIf\t1\t8\t0\tspace@0:1\t1\t0" := by decide +kernel

example : Token.row ⟨.kwIf, ⟨0, 7⟩, [], .normal, ⟨false, true⟩⟩ =
    "kwIf\t0\t7\t0\t\t0\t1" := by decide +kernel

example : Token.row ⟨.kwIf, ⟨0, 2⟩, [], .normal, .plain⟩ =
    "kwIf\t0\t2\t0\t" := by decide +kernel

end Spec.TypeScript
