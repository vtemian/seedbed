import Proofs.TypeScript.Parser.DriverSignatureFinish
import Spec.TypeScript.Full.AccessorSignatureRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.accessor_signature

open Spec.TypeScript

abbrev calls (src : Slice U8) (l : Lead) := signature.calls src l.q.depth

abbrev delivers (src : Slice U8) (s : full.Parser) (l : Lead) (a : Initial.Reply Full.Node) :=
  Delivers src (l.q.depth.val + 1) (nodePost src s a)

abbrev endAt (src : Slice U8) (l : Lead) (ctx : Initial.Context) (kw : Token) :=
  Full.accessorDone (specSource src) ctx l.q.pos.val (calls src l) l.getter kw

structure Ready (src : Slice U8) (s t : full.Parser) (l : Lead) (ctx : Initial.Context)
    (kw : Token) (pos : Usize) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : l.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src l.q.depth.val
  saved : l.saved = s.log.live
  ext : full.Extends s t
  start : kw.span.start = l.keyword.start.val
  lo : l.keyword.start.val ≤ pos.val
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t u : full.Parser} {l : Lead} {ctx : Initial.Context}
  {kw : Token} {pos stop : Usize} {first tr : Initial.Derivation}

theorem Ready.push (h : Ready src s t l ctx kw pos first) (more : full.Extends t u)
    (advance : pos.val ≤ stop.val)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    Ready src s u l ctx kw stop (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.start, h.lo.trans advance, by simp [tokens, h.tokens, Initial.Derivation.append]⟩

theorem Ready.move (h : Ready src s t l ctx kw pos first) (more : full.Extends t u)
    (same : u.log.tokens = t.log.tokens) : Ready src s u l ctx kw pos first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children, h.saved,
    h.ext.trans more, h.start, h.lo, by rw [same, h.tokens]⟩

structure Tail.Valid (src : Source) (t : full.Parser) (tail : Tail) (n : Full.Node)
    (types : Option Full.Delimited) (ps : Full.Delimited) : Prop where
  «name» : full.Means src t tail.head.key.id n
  generic : full.resolveOptionalItems src (full.decode src t.nodes.val) tail.head.types =
      some (types.map Full.Delimited.items)
  params : full.ItemsRel src t tail.parameters ps.items tail.parameters.span.stop.val

variable {tail : Tail} {n : Full.Node} {types : Option Full.Delimited} {ps : Full.Delimited}

theorem Tail.Valid.grow {source : Source} (h : tail.Valid source t n types ps)
    (more : full.Extends t u) : tail.Valid source u n types ps :=
  ⟨h.name.grow more.2.2.1, full.resolveOptionalItems_grow h.generic more.2.2.1,
    h.params.grow more.2.2.1⟩

def Tail.node (tail : Tail) (ty body : Option full.NodeId) (stop : Usize) : full.Node :=
  ⟨⟨tail.head.key.lead.keyword.start, stop⟩, tail.head.key.lead.q.context,
    if tail.head.key.lead.getter then
      .GetAccessor tail.head.key.id tail.head.types tail.parameters ty body
    else .SetAccessor tail.head.key.id tail.head.types tail.parameters ty body⟩

private theorem emit_eq (t : full.Parser) (tail : Tail) (ty body : Option full.NodeId) (stop : Usize) :
    emit t tail ty body stop = publish t (tail.node ty body stop) := by
  cases h : tail.head.key.lead.getter <;> simp [emit, Tail.node, h]

theorem emit_spec (h : Ready src s t tail.head.key.lead ctx kw stop first)
    (valid : tail.Valid (specSource src) t n types ps)
    {ty body : Option full.NodeId} {v block : Option Full.Node}
    (ht : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v)
    (hb : full.resolveOptional (full.decode (specSource src) t.nodes.val) body = some block)
    (hi : stop.val ≤ (specSource src).length) (label : String) :
    emit t tail ty body stop ⦃ next out => delivers src s tail.head.key.lead
      (Initial.markReply .accessor_signature label tail.head.key.lead.q.pos.val
        (.hit (Full.accessorNode ctx tail.head.key.lead.getter kw (n, types, ps, v) stop.val block)
          stop.val first)) next out ⦄ := by
  let value := Full.accessorNode ctx tail.head.key.lead.getter kw (n, types, ps, v) stop.val block
  let node := tail.node ty body stop
  have limits : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ (specSource src).length := ⟨h.lo, hi⟩
  have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      node = some value := by
    have «name» := valid.name
    unfold full.Means at «name»
    rw [full.decodeNode, ite_eq_left limits]
    cases hg : tail.head.key.lead.getter <;>
      simp only [node, Tail.node, value, Full.accessorNode, Full.Node.accessor, hg, ↓reduceIte,
        Bool.false_eq_true, full.resolveAccessor, «name», valid.generic, valid.params.2,
        h.context, h.start, ht, hb, specSpan] <;> rfl
  have span : value.span = specSpan node.span := by
    cases hg : tail.head.key.lead.getter <;>
      simp [value, node, Tail.node, Full.accessorNode, Full.Node.accessor, hg,
        Full.Node.inContext, Full.Node.span, specSpan, h.start]
  rw [emit_eq]
  apply WP.spec_mono (publish_spec h.ext.2.1 h.width decode span)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans grow, Or.inl size⟩
  exact Delivers.done ⟨h.ext.trans grow, _, _, _, rfl, ⟨item, rfl, rel⟩, by rw [same]; exact h.tokens⟩

end seedbed_typescript.parser.driver.accessor_signature
