import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.ChoicePlan

inductive Selector where
  | childSpan
  | innerRange

structure Probe where
  role : String
  selector : Selector

def Probe.read (p : Probe) (n : Node) : Option Span :=
  match p.selector with
  | .childSpan => (n.atRole p.role).map Node.span
  | .innerRange => (n.itemsAt p.role).map fun xs =>
      ⟨(xs.values.head?.map fun v => v.span.start).getD xs.span.start, xs.span.stop⟩

structure Arm (r : Rule) where
  key : Alternative r
  probe : Probe

structure Plan (r : Rule) where
  owner : Kind
  arms : List (Arm r)

variable {r : Rule}

def inspect (n : Node) : List (Arm r) → ChoiceAnswer r
  | [] => none
  | a :: rest => match a.probe.read n with
    | none => inspect n rest
    | some span => some (a.key, span)

def Plan.run (plan : Plan r) (_ : CheckEnv) (v : Visit) : ChoiceAnswer r :=
  if v.node.kind == plan.owner then inspect v.node plan.arms else none

def ctorPlan : Plan .constructor_check :=
  ⟨.«constructor», [
    ⟨⟨"type_parameters", by decide⟩, ⟨"typeParameters", .innerRange⟩⟩,
    ⟨⟨"return_type", by decide⟩, ⟨"type", .childSpan⟩⟩]⟩

theorem ctor_exact (env : CheckEnv) (v : Visit) :
    ctorPlan.run env v = constructorIssue env v := by
  simp only [Plan.run, ctorPlan, inspect, Probe.read, constructorIssue]
  cases v.node.kind == .«constructor» with
  | false => rfl
  | true =>
    cases v.node.itemsAt "typeParameters"
    · cases v.node.atRole "type" <;> rfl
    · rfl

end Spec.TypeScript.Full.ChoicePlan
