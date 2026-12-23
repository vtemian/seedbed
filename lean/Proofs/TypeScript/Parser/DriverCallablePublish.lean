import Proofs.TypeScript.Parser.DriverParenPublish
import Spec.TypeScript.Full.CallableRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

def Origin.Rel (src : Source) (s : full.Parser) (ctx : Initial.Context) :
    Origin → Full.CallableOrigin → Prop
  | .Function, .function => True
  | .Constructor id, .construct m _ =>
    full.resolveOptional (full.decode src s.nodes.val) id =
      some (m.map fun t => Full.Node.inContext ctx t.span .abstractKeyword .nil)
  | _, _ => False

def firstByte (origin : Full.CallableOrigin) (types : Option Full.Delimited)
    (ps : Full.Delimited) : Nat :=
  match origin with
  | .function => (types.getD ps).span.start
  | .construct modifier kw => (modifier.getD kw).span.start

structure Tail.Valid (src : Source) (s : full.Parser) (ctx : Initial.Context)
    (tail : Tail) (origin : Full.CallableOrigin) (types : Option Full.Delimited)
    (ps : Full.Delimited) : Prop where
  context : tail.head.lead.q.context = full.project ctx
  site : Origin.Rel src s ctx tail.head.origin origin
  start : tail.head.start.val = firstByte origin types ps
  typeParameters : full.resolveOptionalItems src (full.decode src s.nodes.val) tail.head.types =
    some (types.map Full.Delimited.items)
  parameters : full.ItemsRel src s tail.parameters ps.items tail.parameters.span.stop.val

variable {src : Source} {s t : full.Parser} {ctx : Initial.Context} {tail : Tail}
  {origin : Full.CallableOrigin} {types : Option Full.Delimited} {ps : Full.Delimited}
  {p : full.Parsed} {v : Full.Node}

theorem Origin.Rel.grow {site : Origin} (h : Origin.Rel src s ctx site origin)
    (hp : s.nodes.val <+: t.nodes.val) : Origin.Rel src t ctx site origin := by
  cases site <;> cases origin
  all_goals first | exact h | exact arrow.optional_grow h hp

theorem Tail.Valid.grow (h : Tail.Valid src s ctx tail origin types ps)
    (hp : s.nodes.val <+: t.nodes.val) : Tail.Valid src t ctx tail origin types ps :=
  ⟨h.context, h.site.grow hp, h.start, full.resolveOptionalItems_grow h.typeParameters hp,
    h.parameters.grow hp⟩

def Tail.node (tail : Tail) (result : full.Parsed) : full.Node :=
  let head := tail.head
  let kind := match head.origin with
    | .Function => full.Kind.FunctionType head.types tail.parameters result.id
    | .Constructor modifier =>
      .ConstructorType head.lead.q.pos modifier head.types tail.parameters result.id
  ⟨⟨head.start, result.span.stop⟩, head.lead.q.context, kind⟩

theorem publish_result_eq (state : full.Parser) (input : Tail) (result : full.Parsed) :
    publish_result state input result = publish state (input.node result) := by
  cases h : input.head.origin <;> simp only [publish_result, Tail.node, h, Std.bind_ok] <;> rfl

theorem Tail.Valid.span (h : Tail.Valid src s ctx tail origin types ps)
    (rel : full.NodeRel src s p v p.span.stop.val) :
    (origin.build ctx tail.head.lead.q.pos.val types ps v).span = specSpan (tail.node p).span := by
  have start := h.start
  change _ = (⟨tail.head.start.val, p.span.stop.val⟩ : Span)
  rw [start]
  cases origin <;> simp only [Full.CallableOrigin.build, Full.Node.functionType,
    Full.Node.constructorType, firstByte, rel.2.1] <;> rfl

theorem Tail.Valid.decode (h : Tail.Valid src s ctx tail origin types ps)
    (rel : full.NodeRel src s p v p.span.stop.val) (lo : tail.head.start.val ≤ p.span.stop.val) :
    full.decodeNode src (full.decode src s.nodes.val) (tail.node p) =
      some (origin.build ctx tail.head.lead.q.pos.val types ps v) := by
  obtain ⟨_, span, means⟩ := rel
  have hi := means.bounds.2
  rw [span] at hi
  have bounds : (tail.node p).span.start.val ≤ (tail.node p).span.stop.val ∧
      (tail.node p).span.stop.val ≤ src.length := ⟨lo, hi⟩
  unfold full.Means at means
  rw [full.decodeNode, ite_eq_left bounds]
  obtain ⟨hc, site, start, ht, hp⟩ := h
  have first : specSpan (tail.node p).span = ⟨firstByte origin types ps, p.span.stop.val⟩ := by
    change (⟨tail.head.start.val, p.span.stop.val⟩ : Span) = _
    rw [start]
  rw [first]
  simp only [Tail.node, hc]
  cases hk : tail.head.origin <;> rw [hk] at site <;> cases origin
  case Function.function =>
    simp only [full.resolveFunctionType, ht, hp.2, means, Full.CallableOrigin.build,
      Full.Node.functionType, firstByte, span]
    rfl
  case Constructor.construct id m kw =>
    rw [Origin.Rel] at site
    simp only [full.resolveConstructorType, site, ht, hp.2, means, Full.CallableOrigin.build,
      Full.Node.constructorType, firstByte, span]
    cases m <;> rfl
  all_goals exact False.elim site

theorem publish_result_spec (valid : s.log.Valid) (h32 : U32.max < Usize.max)
    (h : Tail.Valid src s ctx tail origin types ps)
    (rel : full.NodeRel src s p v p.span.stop.val) (lo : tail.head.start.val ≤ p.span.stop.val) :
    publish_result s tail p ⦃ next out =>
      Published src s (origin.build ctx tail.head.lead.q.pos.val types ps v)
        p.span.stop.val next out ⦄ := by
  rw [publish_result_eq]
  exact driver.publish_spec valid h32 (h.decode rel lo) (h.span rel)

end seedbed_typescript.parser.driver.callable
