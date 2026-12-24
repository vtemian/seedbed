import Proofs.TypeScript.Parser.DriverClassWrap
import Proofs.TypeScript.Parser.DriverChain
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_element

open Spec.TypeScript

def Phase.target : Phase → rule.NodeRule
  | .Static => .StaticBlock
  | .Getter => .GetAccessor
  | .Setter => .SetAccessor
  | .Constructor => .ConstructorDeclaration
  | .Index => .IndexSignature
  | .Method => .MethodDeclaration
  | .Accessor => .AutoAccessor
  | .Property => .PropertyDeclaration

def Phase.label : Phase → String
  | .Static => "static_block"
  | .Getter => "getter"
  | .Setter => "setter"
  | .Constructor => "constructor"
  | .Index => "index"
  | .Method => "method"
  | .Accessor => "accessor"
  | .Property => "property"

def Phase.weight : Phase → Nat
  | .Static => 6
  | .Getter => 5
  | .Setter => 4
  | .Constructor => 3
  | .Index => 2
  | .Method => 1
  | .Accessor => 0
  | .Property => 0

def Phase.scope (p : Plan) : Phase → Initial.Context
  | .Method | .Accessor | .Property => p.ctx.enter .classNamed
  | _ => p.ctx

def Phase.next (p : Plan) : Phase :=
  if p.ctx.flags.classMember.any (·.accessor) then .Accessor else .Property

def Phase.input (phase : Phase) (p : Plan) : full.Request :=
  { p.q with context := full.project (phase.scope p) }

abbrev Phase.child (phase : Phase) (p : Plan) :=
  nodeRun p.source p.q.depth.val phase.target (phase.scope p) p.q.pos.val

def Phase.answer (p : Plan) : Phase → Initial.Reply Full.Node
  | .Static => Full.classStaticCase p.ctx p.read p.q.pos.val
  | .Getter => Full.classGetterCase p.ctx p.read p.q.pos.val
  | .Setter => Full.classSetterCase p.ctx p.read p.q.pos.val
  | .Constructor => Full.classConstructorCase p.ctx p.read p.q.pos.val
  | .Index => Full.classIndexCase p.ctx p.read p.q.pos.val
  | .Method => Full.classMethodCase p.ctx p.read p.q.pos.val
  | .Accessor => Initial.markReply .class_element "accessor" p.q.pos.val (Phase.child .Accessor p)
  | .Property => Initial.markReply .class_element "property" p.q.pos.val (Phase.child .Property p)

def Phase.rest (p : Plan) : Phase → Initial.Reply Full.Node
  | .Static => Phase.answer p .Getter
  | .Getter => Phase.answer p .Setter
  | .Setter => Phase.answer p .Constructor
  | .Constructor => Phase.answer p .Index
  | .Index => Phase.answer p .Method
  | .Method => Phase.answer p (Phase.next p)
  | .Accessor | .Property => .fail .miss

theorem Phase.bare {phase : Phase} {p : Plan} {v : Full.Node} {q : Nat} {tr : Initial.Derivation}
    (hit : phase.child p = .hit v q tr) :
    Full.ClassResult (phase.scope p) v := by
  cases phase with
  | Static =>
    exact Full.class_static_block_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx) (d := p.q.depth.val) (pos := p.q.pos.val) hit
  | Getter =>
    exact Full.class_get_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx) (d := p.q.depth.val) (pos := p.q.pos.val) p.inside hit
  | Setter =>
    exact Full.class_set_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx) (d := p.q.depth.val) (pos := p.q.pos.val) p.inside hit
  | Constructor =>
    exact Full.class_constructor_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx) (d := p.q.depth.val) (pos := p.q.pos.val) hit
  | Index =>
    exact Full.class_index_signature_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx) (d := p.q.depth.val) (pos := p.q.pos.val) hit
  | Method =>
    exact Full.class_method_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx.enter .classNamed) (d := p.q.depth.val) (pos := p.q.pos.val) p.inside hit
  | Accessor =>
    exact Full.class_auto_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx.enter .classNamed) (d := p.q.depth.val) (pos := p.q.pos.val) hit
  | Property =>
    exact Full.class_property_declaration_bare (extra := Full.driverRules)
      (src := p.source) (ctx := p.ctx.enter .classNamed) (d := p.q.depth.val) (pos := p.q.pos.val) hit

theorem Phase.step (phase : Phase) (p : Plan) :
    phase.answer p = Initial.choiceReply
      (Initial.markReply .class_element phase.label p.q.pos.val (phase.child p)) (phase.rest p) := by
  cases phase
  case Method =>
    simp only [answer, Full.classMethodCase, Full.classFieldCase, rest, Phase.next]
    split <;> rfl
  case Accessor =>
    change Phase.answer p .Accessor = Initial.choiceReply (Phase.answer p .Accessor) (.fail .miss)
    cases Phase.answer p .Accessor with
    | hit => rfl
    | fail why => cases why <;> rfl
  case Property =>
    change Phase.answer p .Property = Initial.choiceReply (Phase.answer p .Property) (.fail .miss)
    cases Phase.answer p .Property with
    | hit => rfl
    | fail why => cases why <;> rfl
  all_goals rfl

theorem child_eq (phase : Phase) (p : Plan) : child p.q phase = ok (phase.input p) := by
  have q : p.q = ⟨p.q.pos, p.q.depth, full.project p.ctx⟩ := by rw [← p.context]
  unfold Phase.input
  rw [q]
  cases phase <;> simp only [child, Std.bind_ok, Phase.scope, full.project,
    Initial.Context.enter, Initial.ContextFlags.enter] <;>
    cases p.ctx.flags.classMember <;> cases p.ctx.flags.ambient <;> rfl

theorem last_eq (p : Plan) : last p.q = ok (Phase.next p) := by
  simp only [last, Phase.next, p.context, full.project]
  cases p.ctx.flags.classMember with
  | none => rfl
  | some f => simp only [Option.any_some, Option.map_some, full.projectClass]; cases f.accessor <;> rfl

theorem request_eq (phase : Phase) (p : Plan) :
    request p.q p.front phase =
      ok (.Call (.Node phase.target) (phase.input p) (.Classes (.Member p.q p.front phase))) := by
  cases phase <;> simp only [request, child_eq, Std.bind_ok] <;> rfl

end seedbed_typescript.parser.driver.class_element
