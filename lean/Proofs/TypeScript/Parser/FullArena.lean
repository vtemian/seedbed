import Proofs.TypeScript.Parser.Trace
import Spec.TypeScript.Full.Tree
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full

open Spec.TypeScript

def projectEntry : Initial.JsxEntry → JsxEntry
  | .expression => .Expression
  | .unary => .Unary
  | .attribute => .Attribute
  | .child _ => .Child

def projectClass (x : Initial.ClassMemberFlags) : ClassMemberFlags :=
  ⟨x.isAsync, x.declared, x.accessor⟩

def project (ctx : Initial.Context) : Context :=
  { ambient := ctx.flags.ambient
    allow_in := ctx.flags.allowIn
    yield_context := ctx.flags.yieldContext
    await_context := ctx.flags.awaitContext
    parameter_outer_await := ctx.flags.parameterOuterAwait
    allow_arrow_return := ctx.flags.allowArrowReturn
    decorator := ctx.flags.decorator
    allow_conditional_type := ctx.flags.allowConditionalType
    in_with_statement := ctx.flags.inWithStatement
    type_probe := ctx.flags.typeProbe
    in_jsdoc := ctx.flags.inJSDoc
    permit_const_modifier := ctx.flags.permitConstModifier
    stop_at_static_block := ctx.flags.stopAtStaticBlock
    jsx_entry := projectEntry ctx.flags.jsxEntry
    declaration_export := ctx.flags.declarationExport
    async_modifier := ctx.flags.asyncModifier
    class_member := ctx.flags.classMember.map projectClass }

def fullFlags (c : Context) : Full.Flags :=
  { ambient := c.ambient
    disallowIn := !c.allow_in
    yieldContext := c.yield_context
    decorator := c.decorator
    awaitContext := c.await_context
    disallowConditionalTypes := !c.allow_conditional_type
    inWithStatement := c.in_with_statement }

theorem fullFlags_project (ctx : Initial.Context) :
    fullFlags (project ctx) = Full.Flags.ofContext ctx := rfl

abbrev Request.freshAt (q : Request) (pos : Usize) : Request :=
  { q with pos, context := { q.context with allow_arrow_return := true } }

theorem Request.fresh_assignment_eq (q : Request) (pos : Usize) :
    q.fresh_assignment pos = ok (q.freshAt pos) := by
  rfl

theorem Request.freshAt_project (q : Request) (pos : Usize) {ctx : Initial.Context}
    (hc : q.context = project ctx) :
    (q.freshAt pos).context = project (ctx.enter .freshAssignment) := by
  simp only [hc]
  rfl

@[step]
theorem Context.root_spec : Context.root ⦃ c => ∀ mode, c = project (.root mode) ⦄ := by
  rw [Context.root, WP.spec_ok]
  intro mode
  rfl

@[step]
theorem Parser.empty_spec (mode : token.Mode) :
    Parser.empty mode ⦃ s => s.mode = mode ∧ s.log.Valid ∧ s.log.live.val = 0 ∧
      s.log.tokens = [] ∧ s.nodes.val = [] ⦄ := by
  unfold Parser.empty
  step as ⟨log, hv, hl, ht⟩
  simp [hv, hl, ht]

@[step]
theorem Parser.push_spec (s : Parser) (n : Node) (h32 : U32.max < Usize.max) :
    Parser.push s n ⦃ r out =>
      (r = .Err .TooLarge ∧ out = s ∧ U32.max < s.nodes.val.length) ∨
      ∃ id, r = .Ok ⟨id, n.span⟩ ∧ id.val = s.nodes.val.length ∧ id.val ≤ U32.max ∧
        out.mode = s.mode ∧ out.log = s.log ∧ out.nodes.val = s.nodes.val ++ [n] ⦄ := by
  unfold Parser.push
  step as ⟨r, hok, herr⟩
  cases r with
  | Ok _ =>
    simp only []
    have hle : s.nodes.len.val ≤ U32.max := by
      by_contra h
      cases herr (by scalar_tac)
    step as ⟨v, hv⟩
    exact Or.inr ⟨s.nodes.len, rfl, by scalar_tac, by scalar_tac, hv⟩
  | Err e =>
    simp only [WP.spec_ok]
    refine Or.inl ⟨rfl, rfl, ?_⟩
    by_contra h
    obtain ⟨x, hx, _⟩ := hok (by scalar_tac)
    cases hx

@[step]
theorem Parser.node_spec (s : Parser) (id : NodeId) :
    Parser.node s id ⦃ r => r = s.nodes.val[id.val]? ⦄ := by
  unfold Parser.node
  dsimp only
  split
  · step as ⟨n, hn⟩
    rw [List.getElem?_eq_getElem (by scalar_tac), hn]
  · rw [List.getElem?_eq_none (by scalar_tac)]
    simp

end seedbed_typescript.parser.full
