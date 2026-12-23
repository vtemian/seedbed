import Proofs.TypeScript.Parser.DriverMemberStop
import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.DriverCursorRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.signature

open Spec.TypeScript

inductive Owner.Valid (src : Source) (t : full.Parser) (ctx : Initial.Context) (start : Usize) :
    Owner → Full.SignatureBuilder → Prop where
  | call : Valid src t ctx start .Call (Full.Node.signature ctx none)
  | construct {kw : Token} (hs : kw.span.start = start.val) :
    Valid src t ctx start .Construct (Full.Node.signature ctx (some kw))
  | method {n : full.NodeId} {question : Option full.NodeId} {v : Full.Node}
      {opt : Option Full.Node} (hn : full.Means src t n v) (hs : v.span.start = start.val)
      (hq : full.resolveOptional (full.decode src t.nodes.val) question = some opt) :
    Valid src t ctx start (.Method n question)
      (fun ts ps ty p => Full.NamedTail.build ctx v opt (.method ts ps ty p))

def Owner.kind (owner : Owner) (types : Option full.Items) (ps : full.Items)
    (ty : Option full.NodeId) : full.Kind :=
  match owner with
  | .Call => .CallSignature types ps ty
  | .Construct => .ConstructSignature types ps ty
  | .Method key question => .MethodSignature key question types ps ty

def Tail.node (tail : Tail) (ty : Option full.NodeId) (ending : Usize) : full.Node :=
  ⟨⟨tail.start, ending⟩, tail.head.lead.q.context,
    tail.head.lead.owner.kind tail.head.types tail.parameters ty⟩

structure Tail.Valid (src : Source) (t : full.Parser) (ctx : Initial.Context) (tail : Tail)
    (build : Full.SignatureBuilder) (types : Option Full.Delimited) (ps : Full.Delimited) :
    Prop where
  context : tail.head.lead.q.context = full.project ctx
  own : Owner.Valid src t ctx tail.head.lead.start tail.head.lead.owner build
  typesRel : full.resolveOptionalItems src (full.decode src t.nodes.val) tail.head.types =
      some (types.map Full.Delimited.items)
  params : full.ItemsRel src t tail.parameters ps.items tail.parameters.span.stop.val
  span : ∀ ty ending, (build types ps ty ending).span = ⟨tail.start.val, ending⟩
  lo : tail.start.val ≤ tail.pos.val

variable {src : Source} {s t : full.Parser} {ctx : Initial.Context} {tail : Tail}
  {build : Full.SignatureBuilder} {types : Option Full.Delimited} {ps : Full.Delimited}

theorem Owner.Valid.grow {owner : Owner} {start : Usize}
    (h : Owner.Valid src s ctx start owner build) (hp : s.nodes.val <+: t.nodes.val) :
    Owner.Valid src t ctx start owner build := by
  cases h with
  | call => exact .call
  | construct hs => exact .construct hs
  | method hn hs hq => exact .method (hn.grow hp) hs (arrow.optional_grow hq hp)

theorem Tail.Valid.grow (h : tail.Valid src s ctx build types ps)
    (hp : s.nodes.val <+: t.nodes.val) : tail.Valid src t ctx build types ps :=
  ⟨h.context, h.own.grow hp, full.resolveOptionalItems_grow h.typesRel hp,
    h.params.grow hp, h.span, h.lo⟩

theorem complete_eq (state : full.Parser) (input : Tail) (ty : Option full.NodeId)
    (ending : Usize) : complete state input ty ending = publish state (input.node ty ending) := by
  cases h : input.head.lead.owner <;>
    simp only [complete, Tail.node, Owner.kind, h, Std.bind_ok] <;> rfl

theorem Tail.Valid.decode {ty : Option full.NodeId} {v : Option Full.Node} {ending : Usize}
    (h : tail.Valid src t ctx build types ps)
    (value : full.resolveOptional (full.decode src t.nodes.val) ty = some v)
    (lo : tail.start.val ≤ ending.val) (hi : ending.val ≤ src.length) :
    full.decodeNode src (full.decode src t.nodes.val) (tail.node ty ending) =
      some (build types ps v ending.val) := by
  have bounds : (tail.node ty ending).span.start.val ≤ (tail.node ty ending).span.stop.val ∧
      (tail.node ty ending).span.stop.val ≤ src.length := ⟨lo, hi⟩
  have own := h.own
  have span : specSpan (tail.node ty ending).span = (build types ps v ending.val).span :=
    (h.span v ending.val).symm
  rw [full.decodeNode, ite_eq_left bounds, span]
  cases site : tail.head.lead.owner <;> rw [site] at own <;> cases own
  case call =>
    simp only [Tail.node, site, Owner.kind, full.resolveCallSignature, h.typesRel, h.params.2,
      value, h.context, Full.Node.signature]
    rfl
  case construct =>
    simp only [Tail.node, site, Owner.kind, full.resolveCallSignature, h.typesRel, h.params.2,
      value, h.context, Full.Node.signature]
    rfl
  case method hn hs hq =>
    unfold full.Means at hn
    simp only [Tail.node, site, Owner.kind, full.resolveMethodSignature, hn, hq, h.typesRel,
      h.params.2, value, h.context, Full.NamedTail.build]
    rfl

end seedbed_typescript.parser.driver.signature
