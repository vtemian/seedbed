import Spec.TypeScript.Full.FileBodies

namespace Spec.TypeScript.Full

theorem pragma_operations_published :
    pragmaBody ∈ fileBodies ∧ referenceBody ∈ fileBodies ∧ amdBody ∈ fileBodies := by
  simp [fileBodies]

theorem pragma_value (src : Source) (t : Trivia) :
    pragma src t = match pragmaName src t with
      | none => none
      | some .reference => some (.reference t.span (referenceDirective src t))
      | some .amdModule =>
        (pragmaArgument src t "name").map fun value => .amd t.span (.moduleName value)
      | some .amdDependency =>
        (pragmaArgument src t "path").map fun path =>
          .amd t.span (.dependency path (pragmaArgument src t "name")) := by
  cases h : pragmaName src t with
  | none => simp [pragma, h]
  | some k =>
    cases k with
    | reference => simp [pragma, h]
    | amdModule =>
      cases arg : pragmaArgument src t "name" <;> simp [pragma, amdDirective, h, arg]
    | amdDependency =>
      cases arg : pragmaArgument src t "path" <;> simp [pragma, amdDirective, h, arg]

def onlyPragma : Option Pragma → List Pragma → Option Pragma
  | none, [item] => some item
  | some item, [] => some item
  | _, _ => none

def remainingPragmas (src : Source) (pos : Nat) : List Pragma :=
  (pragmaPrefix src pos).filterMap (pragma src)

theorem onlyPragma_start (src : Source) :
    onlyPragma none (remainingPragmas src 0) = singlePragma src := by
  change onlyPragma none (filePragmas src) = _
  rw [singlePragma]
  cases filePragmas src with
  | nil => rfl
  | cons _ rest => cases rest <;> rfl

theorem onlyPragma_step (src : Source) (pos : Nat) (prior : Option Pragma) :
    onlyPragma prior (remainingPragmas src pos) =
      match Initial.triviaStep src pos with
      | .ok (some t) =>
        match pragma src t with
        | none => onlyPragma prior (remainingPragmas src t.span.stop)
        | some item =>
          if prior.isSome then none
          else onlyPragma (some item) (remainingPragmas src t.span.stop)
      | .ok none | .error _ => prior := by
  rw [remainingPragmas, pragmaPrefix]
  cases h : Initial.triviaStep src pos with
  | error => cases prior <;> rfl
  | ok r =>
    cases r with
    | none => cases prior <;> rfl
    | some t =>
      simp only [List.filterMap_cons]
      cases pragma src t with
      | none => rfl
      | some p =>
        cases prior with
        | some => rfl
        | none =>
          unfold remainingPragmas
          cases (pragmaPrefix src t.span.stop).filterMap (pragma src) <;> rfl

def Pragma.choice (p : Pragma) : Alternative .pragma :=
  match p.name with
  | .reference => ⟨"reference", by decide⟩
  | .amdModule => ⟨"amd_module", by decide⟩
  | .amdDependency => ⟨"amd_dependency", by decide⟩

def Pragma.referenceValue : Pragma → Option ReferenceDirective
  | .reference _ v => some v
  | .amd .. => none

def Pragma.amdValue : Pragma → Option AmdDirective
  | .reference .. => none
  | .amd _ v => some v

def ReferenceDirective.choice : ReferenceDirective → Alternative .reference_directive
  | .noDefaultLib => ⟨"no_default_lib", by decide⟩
  | .types .. => ⟨"types", by decide⟩
  | .lib .. => ⟨"lib", by decide⟩
  | .path .. => ⟨"path", by decide⟩
  | .invalid => ⟨"invalid", by decide⟩

def AmdDirective.choice : AmdDirective → Alternative .amd_directive
  | .moduleName _ => ⟨"module", by decide⟩
  | .dependency .. => ⟨"dependency", by decide⟩

theorem pragmaBody_run (kind : FileKind) (src : Source) :
    pragmaBody.run kind src = (singlePragma src).map Pragma.choice := by
  change pragmaLabel kind src = _
  rw [pragmaLabel]
  cases singlePragma src with
  | none => rfl
  | some p =>
    cases p with
    | reference => rfl
    | amd _ a => cases a <;> rfl

theorem referenceBody_run (kind : FileKind) (src : Source) :
    referenceBody.run kind src =
      ((singlePragma src).bind Pragma.referenceValue).map ReferenceDirective.choice := by
  change referenceLabel kind src = _
  rw [referenceLabel]
  cases singlePragma src with
  | none => rfl
  | some p =>
    cases p with
    | reference _ v => cases v <;> rfl
    | amd => rfl

theorem amdBody_run (kind : FileKind) (src : Source) :
    amdBody.run kind src = ((singlePragma src).bind Pragma.amdValue).map AmdDirective.choice := by
  change amdLabel kind src = _
  rw [amdLabel]
  cases singlePragma src with
  | none => rfl
  | some p =>
    cases p with
    | reference => rfl
    | amd _ a => cases a <;> rfl

end Spec.TypeScript.Full
