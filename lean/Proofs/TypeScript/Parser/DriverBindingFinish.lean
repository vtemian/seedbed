import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverBindingWrap
import Spec.TypeScript.Full.BindingPropertyRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_element

open Spec.TypeScript

variable {src : reader.Input} {s t u : full.Parser} {depth pos next : Nat} {ctx : Initial.Context}
  {dots key : Option Full.Node} {binding : Full.Node} {r : Reply} {first : Initial.Derivation}

abbrev result (src : reader.Input) (pos : Nat) (s : full.Parser) (a : Initial.Reply Full.Node) : Post :=
  fun reply out => dispatch.StagePost (dispatch.ElementValue src.spec pos) s reply out a

private def bindingValue (owner : Rule) (src : Source) (pos : Nat) :=
  if owner = .binding_element then dispatch.ElementValue src pos else dispatch.CursorValue src pos

private theorem published_value {src : Source} {out : full.Parser} {x : dispatch.Value}
    {init : Option Full.Node} {stop : Nat} {owner : Rule}
    (h : dispatch.CursorValue src pos out x (Full.Node.binding ctx dots key binding init) stop) :
    bindingValue owner src pos out x (Full.Node.binding ctx dots key binding init) stop := by
  unfold bindingValue
  split <;> exact h

private def marked (owner : Rule) (label : String) (ctx : Initial.Context) (pos : Nat)
    (dots key : Option Full.Node) (binding : Full.Node) (next : Nat)
    (first : Initial.Derivation) (init : Initial.Reply Full.Node) : Initial.Reply Full.Node :=
  match Initial.optReply next init with
  | .fail why => .fail why
  | .hit value stop last =>
    Initial.markReply owner label pos
      (.hit (Full.Node.binding ctx dots key binding value) stop (first.append last))

private theorem publish_item [src.Fresh] {i : Option full.Parsed} {init : Option Full.Node}
    {head : Head} {a : Initial.Reply Full.Node} {tr : Initial.Derivation} {owner : Rule}
    (h32 : U32.max < Usize.max) (ext : full.Extends s u) (hc : head.context = full.project ctx)
    (hd : OptionalNode src.spec u head.dots dots)
    (hk : OptionalNode src.spec u head.property key)
    (hn : full.NodeRel src.spec u head.«name» binding next)
    (hi : OptionalNode src.spec u i init)
    (lo : (dots.getD (key.getD binding)).span.start ≤ (init.getD binding).span.stop)
    (hit : a = .hit (Full.Node.binding ctx dots key binding init) (init.getD binding).span.stop tr)
    (tokens : trace.view u.log.entries = trace.view s.log.entries ++ tr.observed) :
    wrap u head i ⦃ next out =>
      Delivers src depth (relatedPost (bindingValue owner src.spec pos) s a) next out ⦄ := by
  apply WP.spec_mono (wrap_spec head i ctx ext.2.1 h32 hc hd hk hn hi lo)
  rintro ⟨step, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · apply Delivers.done
    exact ⟨ext.trans more, Or.inl size⟩
  · apply Delivers.done
    refine ⟨ext.trans more, _, _, tr, hit, ?_, by rw [log]; exact tokens⟩
    exact published_value (Or.inl ⟨p, rfl, rel⟩)

private theorem finish_at [src.Fresh] {a : Initial.Reply Full.Node} (owner : Rule) (label : String) (head : Head)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (hp : head.saved = s.log.live) (hc : head.context = full.project ctx)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (hd : OptionalNode src.spec t head.dots dots)
    (hk : OptionalNode src.spec t head.property key)
    (hn : full.NodeRel src.spec t head.«name» binding next)
    (lo : (dots.getD (key.getD binding)).span.start ≤ next)
    (prior : pos ≤ next) (advance : ∀ v stop tr, a = .hit v stop tr → next ≤ stop)
    (post : dispatch.StagePost (dispatch.CursorValue src.spec next) t r u a)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    finish u head r ⦃ nextStep out =>
      Delivers src depth (relatedPost (bindingValue owner src.spec pos) s
        (marked owner label ctx pos dots key binding next first a)) nextStep out ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have endName : binding.span.stop = next := by rw [hn.2.1, hn.1]; rfl
  unfold finish
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [hp]
      apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss =>
        refine publish_item (tr := ⟨first.tokens,
          ⟨owner, label, pos, next⟩ :: first.marks⟩) h32 grow hc
          (hd.grow more) (hk.grow more) (hn.grow more) OptionalNode.none ?_ ?_ ?_
        · exact lo.trans endName.symm.le
        · rw [reply.2]
          simp [marked, Initial.optReply, Initial.markReply, Initial.Derivation.append, endName]
        · rw [reply.1, Initial.Derivation.observed_clear _ _ _ _ _ _ quiet.1 quiet.2]
          exact ht
      all_goals
        rw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
        first | exact reply | (rw [reply]; rfl)
  | Ok x =>
    obtain ⟨v, stop, tr, hit, relation, tokens⟩ := reply
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec relation (advance v stop tr hit)
    have span : v.span.stop = item.node.span.stop.val := congrArg Span.stop valid.node_rel.2.1
    have le : next ≤ v.span.stop := valid.lo.trans span.symm.le
    rw [hit, valid.end_eq]
    simp only [unpack, Std.bind_ok]
    apply WP.spec_bind (wrap_spec head (some item.node) ctx grow.2.1 h32 hc (hd.grow more)
      (hk.grow more) (hn.grow more) (OptionalNode.some valid.node_rel) (lo.trans le))
    rintro ⟨step, out⟩ published
    apply WP.spec_bind (cursor.carry_spec (stop := item.stop) published (prior.trans le)
      (span.le.trans valid.gap) valid.bound)
    rintro k ⟨bigger, same, (⟨rfl, size⟩ | ⟨value, rfl, built⟩)⟩
    · rw [WP.spec_ok]
      exact Delivers.done ⟨grow.trans bigger, Or.inl size⟩
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow.trans bigger, _, _, _, rfl, published_value built, ?_⟩
    simp [same, tokens, ht, quiet.1, quiet.2, Initial.Derivation.append]

theorem finish_spec [src.Fresh] {a : Initial.Reply Full.Node} (head : Head)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (hp : head.saved = s.log.live) (hc : head.context = full.project ctx)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (hd : OptionalNode src.spec t head.dots dots)
    (hk : OptionalNode src.spec t head.property none)
    (hn : full.NodeRel src.spec t head.«name» binding next)
    (lo : (dots.getD binding).span.start ≤ next)
    (prior : pos ≤ next) (advance : ∀ v stop tr, a = .hit v stop tr → next ≤ stop)
    (post : dispatch.StagePost (dispatch.CursorValue src.spec next) t r u a) :
    finish u head r ⦃ nextStep out => Delivers src depth (result src pos s
      (Full.bindingElementFinish ctx pos dots binding next first a)) nextStep out ⦄ :=
  finish_at (pos := pos) (depth := depth) .binding_element "item" head h h32 ext hp hc ht
    hd hk hn lo prior advance post

theorem property_finish_spec [src.Fresh] {a : Initial.Reply Full.Node} (head : Head)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (hp : head.saved = s.log.live) (hc : head.context = full.project ctx)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (hd : OptionalNode src.spec t head.dots dots)
    (hk : OptionalNode src.spec t head.property key)
    (hn : full.NodeRel src.spec t head.«name» binding next)
    (lo : (dots.getD (key.getD binding)).span.start ≤ next)
    (prior : pos ≤ next) (advance : ∀ v stop tr, a = .hit v stop tr → next ≤ stop)
    (post : dispatch.StagePost (dispatch.CursorValue src.spec next) t r u a) :
    finish u head r ⦃ nextStep out => Delivers src depth (cursorPost src pos s
      (Full.propertyFinish ctx pos dots key binding next first a)) nextStep out ⦄ :=
  finish_at (pos := pos) (depth := depth) .binding_property
    (if key.isSome then "renamed" else "shorthand") head h h32 ext hp hc ht hd hk hn lo prior advance post

end seedbed_typescript.parser.driver.binding_element
