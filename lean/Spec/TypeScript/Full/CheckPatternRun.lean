import Spec.TypeScript.Full.CheckPatternRank
import Spec.TypeScript.Full.CheckWritePath
import Spec.TypeScript.Full.CheckAbruptRun

namespace Spec.TypeScript.Full.PatternCheck

abbrev Place := Option (Bool × Option Span)

structure Rest where
  last : Option Span
  comma : Option Span
  renamed : Option Span
  initializer : Option Span

structure Spread where
  lastArray : Option Span
  lastObject : Option Span
  initializer : Option Span
  nested : Option Span
  target : Option Span
  optional : Option Span

def restRuns (env : CheckEnv) (v : Visit) : Rest :=
  ⟨restLast.run env v, restTrailing.run env v, PatternCheck.renamed.run env v,
    restInitializer.run env v⟩

def spreadRuns (env : CheckEnv) (v : Visit) : Spread :=
  ⟨PatternCheck.lastArray.run env v, PatternCheck.lastObject.run env v,
    spreadInitializer.run env v, PatternCheck.nested.run env v,
    PatternCheck.target.run env v, PatternCheck.optional.run env v⟩

def name (n : Node) : Option Node :=
  if n.kind == .bindingElement && n.hasRole "dotDotDotToken" then n.atRole "name" else none

def spreads (k : Kind) : Bool := k == .spreadElement || k == .spreadAssignment

def eligible (n owner : Node) (outer : List Ancestor) : Bool :=
  if owner.kind.literalPattern then spreads n.kind && assignmentPath outer
  else owner.kind.bindingPattern && (name n).isSome

def trailing (xs : Initial.Items Node) : Option Span :=
  if xs.trailingComma then some ⟨xs.span.stop - 1, xs.span.stop⟩ else none

def located (span : Span) (xs : Initial.Items Node) : Place :=
  xs.values.getLast?.map fun last => (last.span == span, trailing xs)

def position (n : Node) : List Ancestor → Place
  | [] => none
  | a :: outer =>
    if eligible n a.parent outer then (restMembers a.parent).bind (located n.span) else none

def comma : Place → Option Span
  | some (true, found) => found
  | _ => none

def early (place : Place) (span : Span) : Option Span :=
  match place with
  | some (false, _) => some span
  | _ => none

def presented (on : Bool) (span : Span) : Option Span := if on then some span else none

def rest (env : CheckEnv) (v : Visit) : Rest :=
  match name v.node with
  | none => ⟨none, comma (position v.node v.path), none, none⟩
  | some key => ⟨early (position v.node v.path) key.span, comma (position v.node v.path),
      presented (v.node.hasRole "propertyName") key.span,
      if v.node.hasRole "initializer" then AbruptCheck.word env key.span.stop .equal else none⟩

def empty : Spread := ⟨none, none, none, none, none, none⟩

def defaultValue (n : Node) : Option Span :=
  (n.atRole "expression").bind fun expr =>
    if expr.simpleAssignment then (expr.atRole "operatorToken").map (·.span) else none

def array (n : Node) (last : Bool) : Spread :=
  if last then {empty with initializer := defaultValue n}
  else {empty with lastArray := some n.span}

def object (env : CheckEnv) (n : Node) (last : Option Span) : Spread :=
  match n.atRole "expression" with
  | none => {empty with lastObject := last}
  | some expr =>
    if expr.withoutParens.kind.literalPattern then
      {empty with lastObject := last, nested := some expr.span}
    else if expr.simpleAssignment then {empty with lastObject := last}
    else {empty with
      lastObject := last
      target := ReferenceCheck.check env false expr
      optional := ReferenceCheck.check env true expr}

inductive Route where
  | array | object | other

def route : Kind → Route
  | .spreadElement => .array
  | .spreadAssignment => .object
  | _ => .other

def evaluate (env : CheckEnv) (n : Node) (last : Bool) : Route → Spread
  | .array => PatternCheck.array n last
  | .object => PatternCheck.object env n (presented (!last) n.span)
  | .other => empty

def spread (env : CheckEnv) (v : Visit) : Spread :=
  match position v.node v.path with
  | none => empty
  | some (last, _) => evaluate env v.node last (route v.node.kind)

theorem name_eq (v : Visit) : restBindingName v = name v.node := by
  unfold restBindingName name Node.hasRole
  cases v.node.kind == .bindingElement && (v.node.atRole "dotDotDotToken").isSome <;> rfl

private def gated (literal on named : Bool) (xs : Initial.Items Node) (span : Span) : Place := do
  if literal then guard on else guard named
  let last ← xs.values.getLast?
  let comma := if xs.trailingComma then some (Span.mk (xs.span.stop - 1) xs.span.stop) else none
  return (last.span == span, comma)

private theorem gated_eq (literal on named : Bool) (xs : Initial.Items Node) (span : Span) :
    gated literal on named xs span =
      if (if literal then on else named) then located span xs else none := by
  unfold gated located trailing
  cases literal <;> cases on <;> cases named <;> cases xs.values.getLast? <;> rfl

private theorem member_kind (n : Node) (off : n.kind.literalPattern = false)
    (other : n.kind.bindingPattern = false) : restMembers n = none := by
  obtain ⟨s, k, fs, f⟩ := n
  change k.literalPattern = false at off
  change k.bindingPattern = false at other
  cases k <;> first | contradiction | (unfold restMembers; rfl)

theorem position_eq (v : Visit) : restPosition v = position v.node v.path := by
  obtain ⟨n, path⟩ := v
  cases path with
  | nil => rfl
  | cons a outer =>
    have shape : restPosition ⟨n, a :: outer⟩ = (restMembers a.parent).bind fun xs =>
        gated a.parent.kind.literalPattern (spreads n.kind && assignmentPath outer)
          (restBindingName ⟨n, a :: outer⟩).isSome xs n.span := rfl
    rw [shape, position, eligible, name_eq]
    simp only [gated_eq]
    cases lit : a.parent.kind.literalPattern with
    | true => cases spreads n.kind && assignmentPath outer <;> cases restMembers a.parent <;> rfl
    | false =>
      cases pat : a.parent.kind.bindingPattern with
      | true => cases (name n).isSome <;> cases restMembers a.parent <;> rfl
      | false =>
        rw [member_kind _ lit pat]
        rfl

private def lastOnly (key : Option Node) (place : Place) : Option Span := do
  let name ← key
  guard (!(← place).1)
  return name.span

private def commaOnly (place : Place) : Option Span := do
  let (true, comma) ← place | none
  comma

private def renamedOnly (key : Option Node) (on : Bool) : Option Span := do
  let name ← key
  guard on
  return name.span

private def defaultOnly (env : CheckEnv) (key : Option Node) (on : Bool) : Option Span := do
  let name ← key
  guard on
  AbruptCheck.word env name.span.stop .equal

theorem rest_eq (env : CheckEnv) (v : Visit) : restRuns env v = rest env v := by
  have shape : restRuns env v = ⟨lastOnly (restBindingName v) (restPosition v),
      commaOnly (restPosition v),
      renamedOnly (restBindingName v) (v.node.hasRole "propertyName"),
      defaultOnly env (restBindingName v) (v.node.hasRole "initializer")⟩ := rfl
  rw [shape, name_eq, position_eq, rest]
  generalize position v.node v.path = place
  cases name v.node <;> cases v.node.hasRole "propertyName" <;>
    cases v.node.hasRole "initializer" <;> rcases place with _ | ⟨_ | _, _⟩ <;> rfl

private def lastSpread (on : Bool) (place : Place) (span : Span) : Option Span := do
  guard on
  guard (!(← place).1)
  return span

private def assigned (on : Bool) (place : Place) (expr : Option Node) : Option Span := do
  guard (on && (← place).1)
  let expr ← expr
  guard expr.simpleAssignment
  return (← expr.atRole "operatorToken").span

private def chosen (on : Bool) (place : Place) (expr : Option Node) : Option Node := do
  guard (on && place.isSome)
  expr

private def nestedOnly (expr : Option Node) : Option Span := do
  let expr ← expr
  guard expr.withoutParens.kind.literalPattern
  return expr.span

private def referenceOnly (env : CheckEnv) (opt : Bool) (expr : Option Node) : Option Span := do
  let expr ← expr
  guard (!expr.withoutParens.kind.literalPattern && !expr.simpleAssignment && expr.badReference opt)
  operandSpan env expr

private theorem assigned_eq (n : Node) (comma : Option Span) :
    assigned true (some (true, comma)) (n.atRole "expression") = defaultValue n := by
  unfold assigned defaultValue
  cases n.atRole "expression" with
  | none => rfl
  | some expr =>
    simp only [Option.bind_some]
    cases h : expr.simpleAssignment <;> cases o : expr.atRole "operatorToken" <;>
      simp [h, o, guard]

private theorem object_eq (env : CheckEnv) (n : Node) (last : Option Span) :
    object env n last = ⟨none, last, none, nestedOnly (n.atRole "expression"),
      referenceOnly env false (n.atRole "expression"),
      referenceOnly env true (n.atRole "expression")⟩ := by
  unfold object nestedOnly referenceOnly ReferenceCheck.check
  cases n.atRole "expression" with
  | none => rfl
  | some expr =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases expr.withoutParens.kind.literalPattern <;> cases expr.simpleAssignment <;>
      cases expr.badReference false <;> cases expr.badReference true <;> rfl

private theorem spread_shape (env : CheckEnv) (v : Visit) : spreadRuns env v =
    ⟨lastSpread (v.node.kind == .spreadElement) (restPosition v) v.node.span,
      lastSpread (v.node.kind == .spreadAssignment) (restPosition v) v.node.span,
      assigned (v.node.kind == .spreadElement) (restPosition v) (v.node.atRole "expression"),
      nestedOnly (chosen (v.node.kind == .spreadAssignment) (restPosition v)
        (v.node.atRole "expression")),
      referenceOnly env false (chosen (v.node.kind == .spreadAssignment) (restPosition v)
        (v.node.atRole "expression")),
      referenceOnly env true (chosen (v.node.kind == .spreadAssignment) (restPosition v)
        (v.node.atRole "expression"))⟩ := rfl

private theorem route_other (k : Kind) (a : (k == .spreadElement) = false)
    (b : (k == .spreadAssignment) = false) : route k = .other := by
  cases k <;> first | rfl | exact absurd a (by decide) | exact absurd b (by decide)

theorem spread_eq (env : CheckEnv) (v : Visit) : spreadRuns env v = spread env v := by
  rw [spread_shape, position_eq, spread]
  rcases position v.node v.path with _ | ⟨last, comma⟩
  · cases v.node.kind == .spreadElement <;> cases v.node.kind == .spreadAssignment <;> rfl
  · dsimp only
    by_cases a : v.node.kind = .spreadElement
    · rw [a]
      cases last with
      | false => rfl
      | true =>
        change (⟨none, none, assigned true (some (true, comma)) (v.node.atRole "expression"),
          none, none, none⟩ : Spread) = _
        rw [assigned_eq]
        rfl
    · by_cases b : v.node.kind = .spreadAssignment
      · rw [b]
        change _ = object env v.node (presented (!last) v.node.span)
        rw [object_eq]
        cases last <;> rfl
      · have p := beq_eq_false_iff_ne.mpr a
        have q := beq_eq_false_iff_ne.mpr b
        rw [route_other _ p q, p, q]
        cases last <;> rfl

theorem parens (n : Node) (on : n.kind = .parenthesizedExpression) :
    ∃ m, n.atRole "expression" = some m ∧ n.withoutParens = m.withoutParens ∧
      sizeOf m < sizeOf n := by
  have found : ∃ m, n.atRole "expression" = some m ∧ n.withoutParens = m.withoutParens := by
    obtain ⟨s, k, fs, f⟩ := n
    change k = .parenthesizedExpression at on
    subst k
    cases fs with
    | child x rest =>
      cases rest
      exact ⟨x, rfl, rfl⟩
  obtain ⟨m, hm, eq⟩ := found
  refine ⟨m, hm, eq, ?_⟩
  unfold Node.atRole at hm
  obtain ⟨⟨k, v⟩, got, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact Node.role_lt (key := k) (List.mem_of_find?_eq_some got)

theorem bare (n : Node) (off : n.kind ≠ .parenthesizedExpression) : n.withoutParens = n := by
  obtain ⟨s, k, fs, f⟩ := n
  change k ≠ .parenthesizedExpression at off
  cases k <;> first | rfl | contradiction

theorem members (n : Node) (on : (n.kind.literalPattern || n.kind.bindingPattern) = true) :
    ∃ role, n.kind.layout[0]? = some (.many role) ∧ restMembers n = n.itemsAt role := by
  obtain ⟨s, k, fs, f⟩ := n
  change (k.literalPattern || k.bindingPattern) = true at on
  cases k <;> first
    | exact absurd on (by decide)
    | cases fs with
      | many xs rest => exact ⟨_, rfl, rfl⟩

end Spec.TypeScript.Full.PatternCheck
