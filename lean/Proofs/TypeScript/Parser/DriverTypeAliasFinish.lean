import Proofs.TypeScript.Parser.DriverTypeDeclarationHead
import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.FullItems
import Proofs.TypeScript.Parser.FullCheckedStop
import Spec.TypeScript.Full.TypeAliasRun
import Spec.TypeScript.Full.ArrayItemsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_alias

open Spec.TypeScript

structure Ready (src : Slice U8) (s t : full.Parser) (lead : type_declaration.Lead)
    (ctx : Initial.Context) (v : Token × Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src lead.q.depth.val
  ext : full.Extends s t
  valid : lead.Valid (specSource src) s lead.q t v lead.pos.val
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t u : full.Parser} {lead : type_declaration.Lead}
    {ctx : Initial.Context} {v : Token × Full.Node} {first : Initial.Derivation}
    {tail : Tail} {ps : Option Full.Delimited}

theorem Ready.grow (h : Ready src s t lead ctx v first)
    (more : full.Extends t u) {next : Initial.Derivation}
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ next.tokens) :
    Ready src s u lead ctx v (first.append next) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width, h.children,
    h.ext.trans more, h.valid.grow more, by simp [seen, h.tokens, Initial.Derivation.append]⟩

def Resolved (src : Slice U8) (t : full.Parser) (params : Option full.Items)
    (ps : Option Full.Delimited) : Prop :=
  full.resolveOptionalItems (specSource src) (full.decode (specSource src) t.nodes.val) params =
    some (ps.map Full.Delimited.items)

theorem Resolved.grow {params : Option full.Items} (h : Resolved src t params ps)
    (more : full.Extends t u) : Resolved src u params ps :=
  full.resolveOptionalItems_grow h more.2.2.1

theorem finish_spec (h : Ready src s t tail.lead ctx v first)
    (params : Resolved src t tail.params ps) (lo : tail.lead.start.val ≤ tail.pos.val)
    (body : full.NodeId) (ty : Full.Node) (pos : Usize)
    (valid : full.Means (specSource src) t body ty)
    (advance : tail.pos.val ≤ pos.val) (bound : pos.val ≤ (specSource src).length) :
    finish src t tail body pos ⦃ next out => Delivers src (tail.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Full.aliasFinish (specSource src) ctx pos.val tail.lead.q.depth.val v ps ty))) next out ⦄ := by
  let q := {tail.lead.q with pos}
  rw [finish, Full.aliasFinish]
  apply WP.spec_bind (jump.checked_stop_spec src t q ctx h.mode h.context h.ext.2.1 bound)
  rintro ⟨r, out⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done
    case Miss => exact False.elim (Full.checkedStopReply_committed post.2)
    case TooLarge => exact ⟨grow, post⟩
    all_goals
      refine ⟨grow, ?_⟩
      simp only [q] at post
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨_, _, tr, hit, ⟨limits, rfl, rfl⟩, seen⟩ := post
    have low := lo.trans (advance.trans limits.1)
    have hi := limits.2
    have ident := (h.valid.grow more).ident
    have types := params.grow more
    have value := valid.grow more.2.2.1
    unfold Resolved at types
    unfold full.Means at ident value
    let n : full.Node :=
      ⟨⟨tail.lead.start, ending⟩, tail.lead.q.context, .TypeAliasDeclaration tail.lead.ident tail.params body⟩
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) out.nodes.val) n =
        some (Full.aliasNode ctx v ps ty ending.val) := by
      rw [full.decodeNode, ite_eq_left ⟨low, hi⟩]
      simp [n, h.context, ident, types, value, Full.aliasNode, h.valid.first]
      rfl
    have span : (Full.aliasNode ctx v ps ty ending.val).span = specSpan n.span := by
      change (⟨v.1.span.start, ending.val⟩ : Span) = _
      rw [h.valid.first]
      rfl
    apply WP.spec_mono (publish_spec grow.2.1 h.width hd span)
    rintro ⟨next, final⟩ ⟨bigger, log, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    simp only [q] at hit
    rw [hit]
    apply Delivers.done
    exact ⟨grow.trans bigger, _, _, _, rfl, ⟨item, rfl, rel⟩,
      by simp [log, seen, h.tokens, Initial.Derivation.append]⟩

end seedbed_typescript.parser.driver.type_alias
