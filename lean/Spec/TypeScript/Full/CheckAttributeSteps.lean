import Spec.TypeScript.Full.CheckAttribute
import Spec.TypeScript.Full.CheckModuleSteps
import Spec.TypeScript.Full.CheckKeyRoute

namespace Spec.TypeScript.Full.Attributes

abbrev Answer := Option (Alternative .attribute_check × Span)

inductive Mode
  | valid
  | plain
  | count
  | key (s : Span)
  | value (s : Span)

def literal (k : Kind) : Bool := k == .stringLiteral || k == .noSubstitutionTemplateLiteral

def says (src : Source) (n : Node) (word : String) : Bool :=
  n.propertyKey src == some (Initial.ascii word)

def chosen (src : Source) (entry : Node) : Mode :=
  match entry.atRole "value" with
  | some value =>
    if literal value.kind then
      if says src value "import" || says src value "require" then .valid else .value value.span
    else .plain
  | none => .plain

def single (src : Source) (entry : Node) : Mode :=
  match entry.atRole "name" with
  | some key =>
    if literal key.kind then
      if says src key "resolution-mode" then chosen src entry else .key key.span
    else .plain
  | none => .plain

def mode (src : Source) (attrs : Node) : Mode :=
  match attrs.childrenAt "elements" with
  | [entry] => single src entry
  | _ => .count

def Mode.isValid : Mode → Bool
  | .valid => true
  | _ => false

def Mode.outcome (whole : Span) : Mode → Except AttributeIssue Bool
  | .valid => .ok true
  | .plain => .ok false
  | .count => .error (⟨"count", by decide⟩, whole)
  | .key s => .error (⟨"key", by decide⟩, s)
  | .value s => .error (⟨"mode", by decide⟩, s)

def Mode.issue (whole : Span) : Mode → Answer
  | .count => some (⟨"count", by decide⟩, whole)
  | .key s => some (⟨"key", by decide⟩, s)
  | .value s => some (⟨"mode", by decide⟩, s)
  | .valid | .plain => none

private def readValue (src : Source) (entry : Node) : Except AttributeIssue Bool := do
  let some value := entry.atRole "value" | return false
  if !literal value.kind then return false
  let mode := value.propertyKey src
  if mode != some (Initial.ascii "import") && mode != some (Initial.ascii "require") then
    throw (⟨"mode", by decide⟩, value.span)
  return true

private def readEntry (src : Source) (entry : Node) : Except AttributeIssue Bool := do
  let some key := entry.atRole "name" | return false
  if !literal key.kind then return false
  if key.propertyKey src != some (Initial.ascii "resolution-mode") then
    throw (⟨"key", by decide⟩, key.span)
  readValue src entry

private theorem value_eq (src : Source) (entry : Node) (whole : Span) :
    readValue src entry = (chosen src entry).outcome whole := by
  rw [readValue, chosen]
  cases entry.atRole "value" with
  | none => rfl
  | some value =>
    dsimp only
    rw [bne, bne, says, says]
    cases literal value.kind <;> cases value.propertyKey src == some (Initial.ascii "import") <;>
      cases value.propertyKey src == some (Initial.ascii "require") <;> rfl

private theorem entry_eq (src : Source) (entry : Node) (whole : Span) :
    readEntry src entry = (single src entry).outcome whole := by
  rw [readEntry, single]
  cases entry.atRole "name" with
  | none => rfl
  | some key =>
    dsimp only
    rw [bne, says, value_eq src entry whole]
    cases literal key.kind <;>
      cases key.propertyKey src == some (Initial.ascii "resolution-mode") <;> rfl

private theorem mode_eq (src : Source) (attrs : Node) :
    resolutionOverride src attrs = (mode src attrs).outcome attrs.span := by
  have shape : resolutionOverride src attrs = (do
      let [entry] := attrs.childrenAt "elements"
        | throw (⟨"count", by decide⟩, attrs.span)
      readEntry src entry) := rfl
  rw [shape, mode]
  match attrs.childrenAt "elements" with
  | [] => rfl
  | _ :: _ :: _ => rfl
  | [entry] => exact entry_eq src entry attrs.span

def assertName (src : Source) (p : Node) : Option Span :=
  if p.kind == .propertyAssignment then
    (p.atRole "name").bind fun key =>
      if key.identifierIs src "assert" then some key.span else none
  else none

def called (env : CheckEnv) (n : Node) : Answer :=
  ((n.childrenAt "arguments")[1]?).bind fun options =>
    if options.kind == .objectLiteralExpression then
      if (n.atRole "expression").any (importTarget env.src) then
        ((options.childrenAt "properties").findSome? (assertName env.src)).map fun s =>
          (⟨"obsolete", by decide⟩, s)
      else none
    else none

private theorem search_eq (src : Source) (xs : List Node) :
    ((xs.find? fun p => p.kind == .propertyAssignment &&
        (p.atRole "name").any (·.identifierIs src "assert")).bind fun p =>
      (p.atRole "name").map Node.span) = xs.findSome? (assertName src) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.find?_cons, List.findSome?_cons, ← ih, assertName]
    cases p.kind == .propertyAssignment with
    | false => rfl
    | true =>
      cases found : p.atRole "name" with
      | none => rfl
      | some key =>
        cases hit : key.identifierIs src "assert" <;>
          simp only [Bool.true_and, Option.any_some, hit, Option.bind_some, found,
            Option.map_some] <;> rfl

private theorem called_eq (env : CheckEnv) (n : Node) : (do
    return (⟨"obsolete", by decide⟩, ← assertionOption env n) : Answer) = called env n := by
  rw [called, assertionOption]
  match n.childrenAt "arguments" with
  | [] => cases (n.atRole "expression").any (importTarget env.src) <;> rfl
  | [_] => cases (n.atRole "expression").any (importTarget env.src) <;> rfl
  | _ :: options :: _ =>
    dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
    rw [← search_eq]
    cases (n.atRole "expression").any (importTarget env.src) <;>
      cases options.kind == .objectLiteralExpression <;> try rfl
    dsimp only [Option.bind_eq_bind]
    cases List.find? _ (options.childrenAt "properties") with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_some]
      cases p.atRole "name" <;> rfl

def entry (env : CheckEnv) (n : Node) (path : List Ancestor) : Answer :=
  (path[1]?.map Ancestor.parent).bind fun owner =>
    if owner.kind == .importType then none
    else (n.atRole "value").bind fun value =>
      if value.kind == .stringLiteral then none
      else (operandSpan env value).map fun s => (⟨"string", by decide⟩, s)

def listed (env : CheckEnv) (n : Node) (path : List Ancestor) : Answer :=
  (path.head?.map Ancestor.parent).bind fun owner =>
    let found := mode env.src n
    if owner.typeOnlyModule && found.isValid then none
    else if n.slotToken 0 == some .kwAssert then
      (OperandCheck.tokenAt env n.span.start).map fun s => (⟨"obsolete", by decide⟩, s)
    else if owner.kind == .importType then found.issue n.span
    else if owner.typeOnlyModule then some (⟨"type_only", by decide⟩, n.span)
    else if found.isValid then some (⟨"value_only", by decide⟩, n.span)
    else none

def steps (env : CheckEnv) (n : Node) (path : List Ancestor) : Answer :=
  if n.kind == .callExpression then called env n
  else if n.kind == .importAttribute then entry env n path
  else if n.kind == .importAttributes then listed env n path
  else none

private theorem item_eq (env : CheckEnv) (n : Node) (path : List Ancestor)
    (on : n.kind = .importAttribute) :
    attributeIssue env ⟨n, path⟩ = entry env n path := by
  simp only [attributeIssue, on]
  match path with
  | [] => rfl
  | [_] => rfl
  | _ :: a :: _ =>
    change (do
      guard (a.parent.kind != .importType)
      let value ← n.atRole "value"
      guard (value.kind != .stringLiteral)
      return (⟨"string", by decide⟩, ← operandSpan env value) : Answer) =
        if a.parent.kind == .importType then none else _
    rw [bne]
    cases a.parent.kind == .importType with
    | true => rfl
    | false =>
      cases n.atRole "value" with
      | none => rfl
      | some value =>
        dsimp only [Option.bind_eq_bind, Option.bind_some]
        rw [bne]
        cases value.kind == .stringLiteral <;> cases operandSpan env value <;> rfl

private theorem listed_eq (env : CheckEnv) (span : Span) (kw : TokenKind)
    (ok : kw ∈ [TokenKind.kwWith, .kwAssert]) (rest : Fields Node _) (flags : Flags) (path : List Ancestor) :
    attributeIssue env ⟨.mk span .importAttributes (.token kw ok rest) flags, path⟩ =
      listed env (.mk span .importAttributes (.token kw ok rest) flags) path := by
  generalize whole : Node.mk span .importAttributes (.token kw ok rest) flags = n
  have at_ : n.span = span := by rw [← whole]; rfl
  have word : n.slotToken 0 = some kw := by
    rw [← whole]
    cases rest with
    | many _ rest => cases rest with
      | flag _ rest => cases rest; rfl
  have shape : attributeIssue env ⟨n, path⟩ = (do
      let owner := (← path.head?).parent
      let mode := resolutionOverride env.src n
      let valid := match mode with | .ok true => true | _ => false
      guard (!(owner.typeOnlyModule && valid))
      if kw == .kwAssert then return (⟨"obsolete", by decide⟩, ← env.firstToken n)
      if owner.kind == .importType then
        let .error issue := mode | none
        return issue
      if owner.typeOnlyModule then return (⟨"type_only", by decide⟩, span)
      guard valid
      return (⟨"value_only", by decide⟩, span)) := by
    rw [← whole]
    rfl
  rw [shape, listed, word, at_]
  cases path with
  | nil => rfl
  | cons a outer =>
    simp only [Option.bind_eq_bind, List.head?_cons, Option.bind_some, Option.map_some, mode_eq,
      Modules.token_eq, at_]
    generalize mode env.src n = found
    generalize OperandCheck.tokenAt env span.start = first
    change _ = if a.parent.typeOnlyModule && found.isValid then none
      else if kw == .kwAssert then _ else _
    cases a.parent.typeOnlyModule <;> cases found <;> cases kw == .kwAssert <;>
      cases a.parent.kind == .importType <;> cases first <;> rfl

theorem steps_eq (env : CheckEnv) (n : Node) (path : List Ancestor) :
    attributeIssue env ⟨n, path⟩ = steps env n path := by
  rw [steps]
  by_cases call : n.kind = .callExpression
  · simp only [attributeIssue, call]
    exact called_eq env n
  by_cases item : n.kind = .importAttribute
  · rw [item_eq env n path item, item]
    rfl
  obtain ⟨span, k, fs, flags⟩ := n
  change k ≠ .callExpression at call
  change k ≠ .importAttribute at item
  cases k <;> first | contradiction | rfl | skip
  cases fs with
  | token kw ok rest => exact listed_eq env span kw ok rest flags path

end Spec.TypeScript.Full.Attributes
