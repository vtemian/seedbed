import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverCursorCut
import Proofs.TypeScript.Parser.DriverNodeRun
import Spec.TypeScript.Full.TupleOperandRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tuple

open Spec.TypeScript

def Shape.rule : Shape → rule.NodeRule
  | .Rest => .«Type»
  | .Named _ _ _ => .TupleElementType

def Shape.build (id : full.NodeId) : Shape → full.Kind
  | .Rest => .RestType id
  | .Named dots labelToken question => .NamedTupleMember dots labelToken question id

def Matches (src : Source) (s : full.Parser) (start : Usize) :
    Shape → Full.TuplePrefix → Prop
  | .Rest, .rest p => p = start.val
  | .Named dots i question, .named d n q =>
    full.resolveOptional (full.decode src s.nodes.val) dots = some d ∧
    full.Means src s i n ∧
    full.resolveOptional (full.decode src s.nodes.val) question = some q ∧
    (d.getD n).span.start = start.val
  | _, _ => False

structure Ready (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (pre : Full.TuplePrefix) (first : Nat → Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.inner.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src head.inner.depth.val
  ext : full.Extends s t
  saved : head.saved = s.log.live
  bounds : head.start.val ≤ head.inner.pos.val ∧ head.inner.pos.val ≤ (specSource src).length
  fields : Matches (specSource src) t head.start head.shape pre
  tokens : ∀ stop, t.log.tokens.map specToken = s.log.tokens.map specToken ++ (first stop).tokens

abbrev read (src : Slice U8) (head : Head) (ctx : Initial.Context) :=
  nodeRun (specSource src) head.inner.depth.val head.shape.rule ctx head.inner.pos.val

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {pre : Full.TuplePrefix} {first : Nat → Initial.Derivation}

private theorem matches_decode {a : Source} {start : Usize} {shape : Shape} {p : full.Parsed}
    {v : Full.Node} (fields : Matches a s start shape pre) (ext : full.Extends s t)
    (rel : full.NodeRel a t p v p.span.stop.val) (lo : start.val ≤ p.span.stop.val) :
    full.decodeNode a (full.decode a t.nodes.val)
      ⟨⟨start, p.span.stop⟩, full.project ctx, shape.build p.id⟩ = some (pre.build ctx v) := by
  have limits := rel.2.2.bounds
  rw [rel.2.1] at limits
  erw [full.decodeNode, ite_eq_left (And.intro lo limits.2)]
  have means := rel.2.2
  unfold full.Means at means
  cases shape <;> cases pre <;> simp only [Matches] at fields
  · simp only [Shape.build, means, Full.TuplePrefix.build, rel.2.1, fields]
    rfl
  · obtain ⟨hd, hn, hq, startEq⟩ := fields
    have dots := arrow.optional_grow (t := t) hd ext.2.2.1
    have question := arrow.optional_grow (t := t) hq ext.2.2.1
    have labelToken := hn.grow (b := t) ext.2.2.1
    unfold full.Means at labelToken
    simp only [Shape.build, dots, labelToken, question, means, Full.TuplePrefix.build,
      Full.Node.namedMember, rel.2.1, startEq]
    rfl

private theorem finish_eq (t : full.Parser) (head : Head) (p : full.Parsed) :
    finish t head p = publish t ⟨⟨head.start, p.span.stop⟩, head.inner.context, head.shape.build p.id⟩ := by
  cases hs : head.shape <;> simp only [finish, hs, Shape.build, Std.bind_ok]

theorem Ready.finish_spec (a : Ready src s t head ctx pre first)
    (u : full.Parser) (item : full.Parsed) (value : Full.Node) (tr : Initial.Derivation)
    (more : full.Extends t u) (rel : full.NodeRel (specSource src) u item value item.span.stop.val)
    (advance : head.inner.pos.val ≤ item.span.stop.val)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    finish u head item ⦃ next out => Delivers src (head.inner.depth.val + 1)
      (cursorPost src head.inner.pos.val s (pre.apply ctx head.inner.pos.val first (.hit value item.span.stop.val tr)))
      next out ⦄ := by
  have decode := matches_decode (ctx := ctx) a.fields more rel (a.bounds.1.trans advance)
  rw [← a.context] at decode
  rw [finish_eq]
  apply WP.spec_mono (publish_spec (s := u) more.2.1 a.wide decode (full.decodeNode_span decode))
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · exact Delivers.done ⟨(a.ext.trans more).trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨(a.ext.trans more).trans grow, _, _, _, rfl, Or.inl ⟨p, rfl, built⟩, ?_⟩
  simp [same, tokens, a.tokens item.span.stop.val]

theorem Ready.finish_cursor_spec (a : Ready src s t head ctx pre first)
    (u : full.Parser) (item : cursor.Read) (value : Full.Node) (tr : Initial.Derivation)
    (more : full.Extends t u) {stop : Nat}
    (valid : item.Valid (specSource src) head.inner.pos.val u value stop)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens) :
    (do let (next, out) ← finish u head item.node
        let k ← cursor.carry next item.stop
        ok (k, out)) ⦃ next out => Delivers src (head.inner.depth.val + 1)
      (cursorPost src head.inner.pos.val s (pre.apply ctx head.inner.pos.val first
        (.hit value item.stop.val tr))) next out ⦄ := by
  have decode := matches_decode (ctx := ctx) a.fields more valid.node_rel (a.bounds.1.trans valid.lo)
  rw [← a.context] at decode
  rw [finish_eq]
  apply WP.spec_bind (publish_spec (s := u) more.2.1 a.wide decode (full.decodeNode_span decode))
  rintro ⟨result, out⟩ published
  apply WP.spec_bind (cursor.carry_spec published valid.lo valid.gap valid.bound)
  rintro k ⟨grow, same, (⟨rfl, size⟩ | ⟨x, rfl, built⟩)⟩
  · rw [WP.spec_ok]
    exact Delivers.done ⟨(a.ext.trans more).trans grow, Or.inl size⟩
  rw [WP.spec_ok]
  apply Delivers.done
  refine ⟨(a.ext.trans more).trans grow, _, _, _, rfl, built, ?_⟩
  simp [same, tokens, a.tokens item.stop.val]

end seedbed_typescript.parser.driver.tuple
