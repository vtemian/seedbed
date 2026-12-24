import Proofs.TypeScript.Parser.FullFileChoices
import Proofs.TypeScript.Parser.FullSourceHintFold
import Spec.TypeScript.Full.FileSourceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.source_file

open Spec.TypeScript

structure SourceFile.Valid (src : Source) (kind : file.FileKind) (x : SourceFile)
    (f : Full.SourceFile src kind.spec) : Prop where
  fileKind : x.source_kind = kind
  mode : kind.spec.mode = specMode x.parser.mode
  span : specSpan x.range = ⟨0, src.length⟩
  statements : ItemsRel src x.parser x.list
    ⟨⟨0, f.selected.stop⟩, f.statements, false⟩ f.selected.stop
  eof : specSpan x.last = f.selected.eof.span
  hints : x.hints.view = Full.sourceHints f.first
  indicator : resolveOptional (decode src x.parser.nodes.val) x.external = some f.indicator
  moduleLabel : Full.indicatorBody.run kind.spec src = some x.module_kind.choice
  reparseLabel : Full.reparseBody.run kind.spec src = x.decision.map file_operation.Reparse.choice
  reparsed : x.again = Full.needsReparse f.first
  log : x.parser.log.Valid
  tokens : x.parser.log.tokens.map specToken = f.trace.tokens

def SourceFile.tree (src : Source) (x : SourceFile) : Option Full.Node :=
  (resolveItems src (decode src x.parser.nodes.val) x.list).map fun statements =>
    Full.sourceRoot (specSpan x.range) x.source_kind.spec.ambient x.hints.view statements
      (specSpan x.last)

abbrev Output := core.result.Result SourceFile file_operation.Failure

def SourcePost (src : Source) (kind : file.FileKind) (d : Nat) : Output → Prop
  | .Ok x => ∃ f, Full.parseFile src kind.spec = .ok f ∧ x.Valid src kind f ∧
      x.tree src = some f.tree ∧ Full.sourceBody.run kind.spec src = some (Full.sourceChoice x.again)
  | .Err (.Pragma issue) => Full.parseFile src kind.spec = .error (.inr issue.view) ∧
      Full.sourceBody.run kind.spec src = none
  | .Err (.Parse stage) => file.Limit src d stage ∨
      (∃ f, Full.parseFile src kind.spec = .ok f ∧ file_hints.Limit src d stage) ∨
      ∃ reason why, stage = .Parse reason ∧ file.Syntax reason why ∧
        Full.parseFile src kind.spec = .error (.inl why) ∧ Full.sourceBody.run kind.spec src = none

variable {src : Source} {kind : file.FileKind} {x : SourceFile}
  {f : Full.SourceFile src kind.spec} {d : Nat}

theorem SourceFile.Valid.tree (h : x.Valid src kind f) : x.tree src = some f.tree := by
  rw [SourceFile.tree, h.statements.2, Option.map_some, h.span, h.fileKind, h.hints, h.eof,
    Full.sourceRoot_eq f]

theorem SourceFile.Valid.rebuild (h : x.Valid src kind f) :
    Spec.TypeScript.rebuild src (x.parser.log.tokens.map specToken) = src := by
  rw [h.tokens]
  exact f.rebuild

theorem SourceFile.Valid.accept (h : x.Valid src kind f)
    (parsed : Full.parseFile src kind.spec = .ok f) : SourcePost src kind d (.Ok x) :=
  ⟨f, parsed, h, h.tree, by rw [h.reparsed]; exact Full.sourceBody_run parsed⟩

theorem reject {error : file_operation.Failure}
    (h : file_operation.ChoicePost src kind d (.Err error)) : SourcePost src kind d (.Err error) := by
  cases error with
  | Pragma issue => exact ⟨h.1, Full.sourceBody_error h.1⟩
  | Parse stage =>
    rcases h with limited | ⟨reason, why, eq, syn, bad, _⟩
    · exact .inl limited
    · exact .inr (.inr ⟨reason, why, eq, syn, bad, Full.sourceBody_error bad⟩)

theorem SourcePost.enough {stage : dispatch.StageError}
    (h : SourcePost src kind d (.Err (.Parse stage))) (budget : Full.ranks.fuel src ≤ d) :
    stage = .Parse .TooLarge ∨ ∃ e why, stage = .Parse e ∧ file.Syntax e why ∧
      Full.parseFile src kind.spec = .error (.inl why) ∧ Full.sourceBody.run kind.spec src = none := by
  rcases h with limit | ⟨_, _, limit⟩ | ordinary
  · exact .inl (limit.enough budget)
  · exact .inl (limit.enough budget)
  · exact .inr ordinary

theorem SourcePost.no_pending {r : Output} (h : SourcePost src kind d r) (target : rule.Rule) :
    r ≠ .Err (.Parse (.Pending target)) := by
  intro eq
  subst r
  rcases h with limited | ⟨_, _, limited⟩ | ⟨_, _, eq, _⟩
  · exact limited.no_pending target rfl
  · exact limited.no_pending target rfl
  · cases eq

end seedbed_typescript.parser.full.source_file
