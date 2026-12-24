import Spec.TypeScript.Full.CheckSuspension
import Spec.TypeScript.Full.CheckOperandRun

namespace Spec.TypeScript.Full.SuspensionCheck

def context := suspensionChecks[0]'(by decide)
def inStatic := suspensionChecks[1]'(by decide)
def script := suspensionChecks[2]'(by decide)
def yielded := suspensionChecks[3]'(by decide)
def defaultAwait := suspensionChecks[4]'(by decide)
def defaultYield := suspensionChecks[5]'(by decide)

structure Waits where
  context : Option Span
  inStatic : Option Span
  script : Option Span

structure Defaults where
  awaits : Option Span
  yields : Option Span

def waitRuns (env : CheckEnv) (v : Visit) : Waits :=
  ⟨context.run env v, inStatic.run env v, script.run env v⟩

def defaultRuns (env : CheckEnv) (v : Visit) : Defaults :=
  ⟨defaultAwait.run env v, defaultYield.run env v⟩

def boundary (k : Kind) : Bool :=
  k.signature || k == .indexSignature || k == .jSDocFunctionType

inductive Step where
  | stop | found | next (binding : Bool)

def step (k : Kind) (binding initial : Bool) : Step :=
  if boundary k then .stop
  else if k == .parameter && (binding || initial) then .found
  else .next (binding || (k == .bindingElement && initial))

def insideStep (binding : Bool) (a : Ancestor) (rest : Bool → Bool) : Bool :=
  match step a.parent.kind binding (a.role == "initializer") with
  | .stop => false
  | .found => true
  | .next b => rest b

def inside : Bool → List Ancestor → Bool
  | _, [] => false
  | binding, a :: rest => insideStep binding a fun b => inside b rest

def staticScope : List Ancestor → Bool
  | [] => false
  | a :: rest =>
    if boundary a.parent.kind then false
    else if a.parent.kind == .classStaticBlockDeclaration then true
    else staticScope rest

inductive Fault where
  | allowed | context | static | script

def fault (env : CheckEnv) (v : Visit) : Fault :=
  if staticScope v.path then .static
  else if v.node.flags.awaitContext then .allowed
  else if !v.topLevel then .context
  else if env.externalModule then .allowed
  else .script

def located (whole : Span) (word : Option Span) : Fault → Waits
  | .allowed => ⟨none, none, none⟩
  | .context => ⟨word, none, none⟩
  | .static => ⟨none, some whole, none⟩
  | .script => ⟨none, none, word⟩

def waits (env : CheckEnv) (v : Visit) : Waits :=
  if v.node.kind == .awaitExpression then
    located v.node.span (OperandCheck.tokenAt env v.node.span.start) (fault env v)
  else ⟨none, none, none⟩

def yields (env : CheckEnv) (v : Visit) : Option Span :=
  if v.node.kind == .yieldExpression && !v.node.flags.yieldContext then
    OperandCheck.tokenAt env v.node.span.start
  else none

inductive Route where
  | awaitValue | yieldValue | other

def route : Kind → Route
  | .awaitExpression => .awaitValue
  | .yieldExpression => .yieldValue
  | _ => .other

def defaultAt (env : CheckEnv) (n : Node) : Route → Defaults
  | .awaitValue => ⟨some n.span, none⟩
  | .yieldValue => ⟨none, OperandCheck.tokenAt env n.span.start⟩
  | .other => ⟨none, none⟩

def suspends (k : Kind) : Bool := k == .awaitExpression || k == .yieldExpression

def defaults (env : CheckEnv) (v : Visit) : Defaults :=
  if suspends v.node.kind && inside false v.path then defaultAt env v.node (route v.node.kind)
  else ⟨none, none⟩

theorem inside_eq (binding : Bool) (path : List Ancestor) :
    insideDefault binding path = inside binding path := by
  induction path generalizing binding with
  | nil => rfl
  | cons a rest ih =>
    rw [insideDefault, inside, insideStep, step]
    change (if boundary a.parent.kind then _ else _) = _
    cases boundary a.parent.kind <;>
      cases a.parent.kind == .parameter && (binding || a.role == "initializer") <;>
        first | rfl | exact ih _

theorem static_eq (path : List Ancestor) :
    (path.find? fun a =>
      functionBoundary a.parent.kind || a.parent.kind == .classStaticBlockDeclaration).any
        (·.parent.kind == .classStaticBlockDeclaration) = staticScope path := by
  induction path with
  | nil => rfl
  | cons a rest ih =>
    rw [List.find?_cons, staticScope, show functionBoundary a.parent.kind = boundary a.parent.kind from rfl]
    cases b : boundary a.parent.kind with
    | true =>
      have off : (a.parent.kind == .classStaticBlockDeclaration) = false := by
        generalize a.parent.kind = k at b ⊢
        cases k <;> first | rfl | exact absurd b (by decide)
      simp only [Bool.true_or, Option.any_some, off, ↓reduceIte]
    | false =>
      cases c : a.parent.kind == .classStaticBlockDeclaration with
      | true => simp only [Bool.or_true, Option.any_some, c, Bool.false_eq_true, ↓reduceIte]
      | false => simpa only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] using ih

private def choice (on still waits top external : Bool) (whole : Span) (word : Option Span) :
    Option (Alternative .await_check × Span) := do
  guard on
  if still then return (⟨"static", by decide⟩, whole)
  guard (!waits)
  let keyword ← word
  if top then
    guard (!external)
    return (⟨"script", by decide⟩, keyword)
  return (⟨"context", by decide⟩, keyword)

private def only (key : Alternative .await_check) (issue : Option (Alternative .await_check × Span)) :
    Option Span := do
  let (found, span) ← issue
  guard (found == key)
  return span

private def parameterOnly (on : Bool) (word : Option Span) : Option Span := do
  guard on
  word

private theorem unfolded (env : CheckEnv) (v : Visit) :
    waitRuns env v =
      let word := OperandCheck.tokenAt env v.node.span.start
      let issue := choice (v.node.kind == .awaitExpression) (staticScope v.path)
        v.node.flags.awaitContext v.topLevel env.externalModule v.node.span word
      ⟨only ⟨"context", by decide⟩ issue, only ⟨"static", by decide⟩ issue,
        only ⟨"script", by decide⟩ issue⟩ := by
  rw [← static_eq]
  rfl

theorem waits_eq (env : CheckEnv) (v : Visit) : waitRuns env v = waits env v := by
  rw [unfolded]
  simp only [waits, fault]
  generalize OperandCheck.tokenAt env v.node.span.start = word
  generalize staticScope v.path = still
  generalize v.node.flags.awaitContext = allowed
  generalize v.topLevel = top
  generalize env.externalModule = external
  generalize v.node.span = whole
  generalize (v.node.kind == .awaitExpression) = on
  cases on <;> cases word <;> cases still <;> cases allowed <;> cases top <;> cases external <;> rfl

theorem yields_eq (env : CheckEnv) (v : Visit) : yielded.run env v = yields env v := by
  change parameterOnly (v.node.kind == .yieldExpression && !v.node.flags.yieldContext)
    (OperandCheck.tokenAt env v.node.span.start) = _
  unfold yields
  cases v.node.kind == .yieldExpression && !v.node.flags.yieldContext <;> rfl

private theorem default_runs (env : CheckEnv) (v : Visit) : defaultRuns env v =
    ⟨parameterOnly (v.node.kind == .awaitExpression && inside false v.path) (some v.node.span),
      parameterOnly (v.node.kind == .yieldExpression && inside false v.path)
        (OperandCheck.tokenAt env v.node.span.start)⟩ := by
  rw [← inside_eq]
  rfl

theorem defaults_eq (env : CheckEnv) (v : Visit) : defaultRuns env v = defaults env v := by
  rw [default_runs, defaults]
  generalize inside false v.path = within
  generalize hk : v.node.kind = k
  cases k <;> cases within <;> rfl

end Spec.TypeScript.Full.SuspensionCheck
