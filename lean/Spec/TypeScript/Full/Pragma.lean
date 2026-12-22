import Spec.TypeScript.Full.PragmaLexeme

namespace Spec.TypeScript.Full

inductive ResolutionMode where
  | absent | importMode | requireMode | invalid
  deriving DecidableEq, Repr

inductive ReferenceDirective where
  | noDefaultLib
  | types (value : Span) (mode : ResolutionMode) (preserve : Bool)
  | lib (value : Span) (preserve : Bool)
  | path (value : Span) (preserve : Bool)
  | invalid
  deriving DecidableEq, Repr

inductive AmdDirective where
  | moduleName (name : Span)
  | dependency (path : Span) (name : Option Span)
  deriving DecidableEq, Repr

inductive Pragma where
  | reference (range : Span) (value : ReferenceDirective)
  | amd (range : Span) (value : AmdDirective)
  deriving DecidableEq, Repr

private def pragmaEquals (src : Source) (span : Option Span) (word : String) : Bool :=
  span.any fun s => s.bytes src == word.toList.map Char.toNat

def resolutionMode (src : Source) (item : Trivia) : ResolutionMode :=
  let mode := pragmaArgument src item "resolution-mode"
  if mode.isNone || pragmaEquals src mode "" then .absent
  else if pragmaEquals src mode "import" then .importMode
  else if pragmaEquals src mode "require" then .requireMode
  else .invalid

def referenceDirective (src : Source) (item : Trivia) : ReferenceDirective :=
  let get := pragmaArgument src item
  let preserve := pragmaEquals src (get "preserve") "true"
  if pragmaEquals src (get "no-default-lib") "true" then .noDefaultLib
  else if let some span := get "types" then .types span (resolutionMode src item) preserve
  else if let some span := get "lib" then .lib span preserve
  else if let some span := get "path" then .path span preserve
  else .invalid

def amdDirective (src : Source) (item : Trivia) (name : PragmaName) : Option AmdDirective := do
  let get := pragmaArgument src item
  match name with
  | .reference => none
  | .amdModule => return .moduleName (← get "name")
  | .amdDependency => return .dependency (← get "path") (get "name")

def pragma (src : Source) (item : Trivia) : Option Pragma := do
  let name ← pragmaName src item
  if name == .reference then return .reference item.span (referenceDirective src item)
  return .amd item.span (← amdDirective src item name)

def Pragma.range : Pragma → Span
  | .reference span _ | .amd span _ => span

def Pragma.name : Pragma → PragmaName
  | .reference _ _ => .reference
  | .amd _ (.moduleName _) => .amdModule
  | .amd _ (.dependency ..) => .amdDependency

theorem pragma_origin {src : Source} {item : Trivia} {p : Pragma}
    (h : pragma src item = some p) :
    item.kind = .lineComment ∧ p.range = item.span ∧ pragmaName src item = some p.name := by
  cases hn : pragmaName src item with
  | none => simp [pragma, hn] at h
  | some name =>
    refine ⟨pragmaName_line hn, ?_⟩
    cases name with
    | reference =>
      simp [pragma, hn] at h
      subst p
      exact ⟨rfl, rfl⟩
    | amdModule =>
      cases ha : pragmaArgument src item "name" <;> simp [pragma, hn, amdDirective, ha] at h
      subst p
      exact ⟨rfl, rfl⟩
    | amdDependency =>
      cases ha : pragmaArgument src item "path" <;> simp [pragma, hn, amdDirective, ha] at h
      subst p
      exact ⟨rfl, rfl⟩

end Spec.TypeScript.Full
