import Spec.TypeScript.Full.FileBodies
import Spec.TypeScript.Full.FileCursorPath

namespace Spec.TypeScript.Full

open Initial

theorem module_operations_published : indicatorBody ∈ fileBodies ∧ reparseBody ∈ fileBodies := by
  simp [fileBodies]

def indicatorChoice (value : Option Node) : Alternative .external_module_indicator :=
  match value with
  | none => ⟨"script", by decide⟩
  | some node =>
    if node.explicitModule then ⟨"explicit", by decide⟩ else ⟨"import_meta", by decide⟩

def replaceChoice (replaced : Bool) : Alternative .reparse_module :=
  if replaced then ⟨"replace", by decide⟩ else ⟨"retain", by decide⟩

variable {src : Source} {kind : Spec.TypeScript.FileKind} {f : SourceFile src kind}

theorem indicatorBody_run (ok : parseFile src kind = .ok f) :
    indicatorBody.run kind src = some (indicatorChoice f.indicator) := by
  change indicatorLabel kind src = _
  simp only [indicatorLabel, ok]
  cases found : f.indicator with
  | none => rfl
  | some n =>
    have valid : n.explicitModule = true ∨ n.isImportMeta src = true := by
      have atRoot : fileModuleIndicator src f.statements = some n := found
      rcases fileModuleIndicator_some.mp atRoot with direct | ⟨_, nested⟩
      · exact .inl direct.1
      · exact .inr nested.1
    cases ex : n.explicitModule with
    | true => simp [ex, indicatorChoice]
    | false =>
      have hm := valid.resolve_left (by simp [ex])
      simp [ex, indicatorChoice, hm, guard]

private theorem picked_candidate {first : List (FirstElement src kind)}
    {steps : List (FileElement src kind)} {stop : Nat} {eof : Token}
    (path : FirstPath src kind 0 first) (enabled : needsReparse first = true)
    (picked : Picks (needsReparse first) 0 (firstCursor first) steps stop eof) :
    steps.head?.map (fun e => e.pass == .reparse) =
      first.head?.map (fun e => e.mark.candidate) := by
  have allowed := enabled
  rw [needsReparse, FileKind.reparseAwait_iff] at allowed
  cases first with
  | nil => simp [needsReparse, FileKind.reparseAwait] at enabled
  | cons x xs =>
    cases path with
    | cons scan ne _ _ =>
      rw [firstCursor, enabled, AwaitCursor.beginFile] at picked
      cases picked with
      | finish last endFile =>
        rw [scan] at last
        cases last
        exact False.elim (ne endFile)
      | cons taken _ _ =>
        cases flag : x.mark.candidate with
        | false =>
          simp [FileKind.reparseAwait, flag] at taken
          cases taken with
          | keep clean => simp [x.original clean, flag]
        | true =>
          simp [FileKind.reparseAwait, flag, allowed.2.2] at taken
          cases taken with
          | replace _ _ pass => simp [pass, flag]

theorem reparseBody_run (ok : parseFile src kind = .ok f) :
    reparseBody.run kind src =
      (if needsReparse f.first then f.first.head?.map fun e => e.mark.candidate
       else none).map replaceChoice := by
  change reparseLabel kind src = _
  simp only [reparseLabel, ok]
  by_cases enabled : needsReparse f.first = true
  · have choice := picked_candidate (firstPath_of_success _ f.original) enabled f.selected.valid
    simp only [enabled, ↓reduceIte, ← choice]
    cases f.selected.items.head? with
    | none => rfl
    | some step =>
      obtain ⟨_, _, pass, _, _, _, _⟩ := step
      cases pass <;> rfl
  · simp [enabled, guard]

theorem module_operations_error {e : FileError} (failed : parseFile src kind = .error e) :
    indicatorBody.run kind src = none ∧ reparseBody.run kind src = none := by
  change indicatorLabel kind src = none ∧ reparseLabel kind src = none
  rw [indicatorLabel, reparseLabel, failed]
  exact ⟨rfl, rfl⟩

end Spec.TypeScript.Full
