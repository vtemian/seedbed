import Proofs.TypeScript.Parser.FullFileIndicatorLabel
import Proofs.TypeScript.Parser.FullFileReparseLabel
import Proofs.TypeScript.Parser.FullPragma
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_operation

open Spec.TypeScript

abbrev ChoiceResult := core.result.Result (file_module.Indicator × Option Reparse) Failure

def NoChoices (src : Source) (kind : file.FileKind) : Prop :=
  Full.indicatorBody.run kind.spec src = none ∧ Full.reparseBody.run kind.spec src = none

def ChoicePost (src : Source) (kind : file.FileKind) (depth : Nat) : ChoiceResult → Prop
  | .Ok (indicator, decision) =>
    (∃ f, Full.parseFile src kind.spec = .ok f) ∧
    Full.indicatorBody.run kind.spec src = some indicator.choice ∧
    Full.reparseBody.run kind.spec src = decision.map Reparse.choice
  | .Err (.Pragma issue) =>
    Full.parseFile src kind.spec = .error (.inr issue.view) ∧ NoChoices src kind
  | .Err (.Parse stage) => file.Limit src depth stage ∨
    ∃ reason why, stage = .Parse reason ∧ file.Syntax reason why ∧
      Full.parseFile src kind.spec = .error (.inl why) ∧ NoChoices src kind

def Accepted (src : Source) (kind : file.FileKind) (depth : Nat) :
    core.result.Result file_reparse.Selected Failure → Prop
  | .Err error => ChoicePost src kind depth (.Err error)
  | .Ok selected => ∃ f, Full.parseFile src kind.spec = .ok f ∧ selected.Valid src kind f

theorem accepted_spec (src : Slice U8) (kind : file.FileKind) (depth : Usize)
    (h32 : U32.max < Usize.max) :
    accepted src kind depth ⦃ r => Accepted (specSource src) kind depth.val r ⦄ := by
  rw [accepted]
  apply WP.spec_bind (file_reparse.read_selected_spec src kind depth h32)
  intro result read
  cases result with
  | Err err =>
    rw [WP.spec_ok]
    rcases read with limit | ⟨reason, why, eq, syn, failed⟩
    · exact .inl limit
    have rejected : Full.parseFile (specSource src) kind.spec = .error (.inl why) := by
      rw [Full.parseFile, failed]
    exact .inr ⟨reason, why, eq, syn, rejected, Full.module_operations_error rejected⟩
  | Ok selected =>
    obtain ⟨f, fileRead, valid⟩ := read
    apply WP.spec_bind (pragma.parse_file_spec src fileRead)
    intro issue checked
    cases issue with
    | some problem =>
      rw [WP.spec_ok]
      have rejected : Full.parseFile (specSource src) kind.spec =
          .error (.inr problem.view) := checked.symm
      exact ⟨rejected, Full.module_operations_error rejected⟩
    | none =>
      rw [WP.spec_ok]
      exact ⟨f, checked.symm, valid⟩

theorem read_choices_spec (src : Slice U8) (kind : file.FileKind) (depth : Usize)
    (h32 : U32.max < Usize.max) :
    read_choices src kind depth ⦃ r => ChoicePost (specSource src) kind depth.val r ⦄ := by
  rw [read_choices]
  apply WP.spec_bind (accepted_spec src kind depth h32)
  intro result post
  cases result with
  | Err error => exact (WP.spec_ok _).mpr post
  | Ok selected =>
    obtain ⟨f, parsed, valid⟩ := post
    apply WP.spec_bind (file_module.parse_external_module_indicator_spec src selected valid parsed)
    rintro ⟨label, id⟩ ⟨same, _⟩
    step with parse_reparse_module_spec src selected valid parsed as ⟨plan, choice⟩
    exact ⟨⟨f, parsed⟩, same, choice⟩

theorem ChoicePost.enough {src : Source} {kind : file.FileKind} {depth : Nat}
    {stage : dispatch.StageError} (h : ChoicePost src kind depth (.Err (.Parse stage)))
    (budget : Full.ranks.fuel src ≤ depth) :
    stage = .Parse .TooLarge ∨ ∃ e why, stage = .Parse e ∧ file.Syntax e why ∧
      Full.parseFile src kind.spec = .error (.inl why) ∧ NoChoices src kind := by
  rcases h with limit | ordinary
  · exact .inl (limit.enough budget)
  · exact .inr ordinary

theorem ChoicePost.no_pending {src : Source} {kind : file.FileKind} {depth : Nat}
    {r : ChoiceResult} (h : ChoicePost src kind depth r) (target : rule.Rule) :
    r ≠ .Err (.Parse (.Pending target)) := by
  intro eq
  subst r
  rcases h with limit | ⟨_, _, eq, _⟩
  · exact limit.no_pending target rfl
  · cases eq

end seedbed_typescript.parser.full.file_operation
