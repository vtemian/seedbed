import Proofs.TypeScript.Parser.DriverLoop
import Proofs.TypeScript.Parser.DriverBindingWrap
import Spec.TypeScript.Full.BindingElementRun
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binding_element

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {depth pos next : Nat} {ctx : Initial.Context}
  {dots : Option Full.Node} {binding : Full.Node} {r : Reply} {first : Initial.Derivation}

abbrev result (src : Slice U8) (s : full.Parser) (a : Initial.Reply Full.Node) : Post :=
  fun reply out => dispatch.StagePost (dispatch.ElementValue (specSource src)) s reply out a

private theorem publish_item {i : Option full.Parsed} {init : Option Full.Node}
    {head : Head} {a : Initial.Reply Full.Node} {tr : Initial.Derivation}
    (h32 : U32.max < Usize.max) (ext : full.Extends s u) (hc : head.context = full.project ctx)
    (hd : OptionalNode (specSource src) u head.dots dots)
    (hn : full.NodeRel (specSource src) u head.«name» binding next)
    (hi : OptionalNode (specSource src) u i init)
    (lo : (dots.getD binding).span.start ≤ (init.getD binding).span.stop)
    (hit : a = .hit (Full.Node.binding ctx dots none binding init) (init.getD binding).span.stop tr)
    (tokens : u.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    wrap u head i ⦃ next out => Delivers src depth (result src s a) next out ⦄ := by
  apply WP.spec_mono (wrap_spec head i ctx ext.2.1 h32 hc hd hn hi lo)
  rintro ⟨step, out⟩ ⟨more, log, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · apply Delivers.done
    exact ⟨ext.trans more, Or.inl size⟩
  · apply Delivers.done
    refine ⟨ext.trans more, _, _, tr, hit, ?_, by rw [log]; exact tokens⟩
    exact ⟨p, rfl, rel⟩

theorem finish_spec {a : Initial.Reply Full.Node} (head : Head)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (hp : head.saved = s.log.live) (hc : head.context = full.project ctx)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hd : OptionalNode (specSource src) t head.dots dots)
    (hn : full.NodeRel (specSource src) t head.«name» binding next)
    (lo : (dots.getD binding).span.start ≤ next)
    (advance : ∀ v stop tr, a = .hit v stop tr → next ≤ stop)
    (post : dispatch.StagePost (NodeValue (specSource src)) t r u a) :
    finish u head r ⦃ nextStep out => Delivers src depth (result src s
      (Full.bindingElementFinish ctx pos dots binding next first a)) nextStep out ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  have endName : binding.span.stop = next := by rw [hn.2.1, hn.1]; rfl
  unfold finish
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [hp]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e
      case Miss =>
        refine publish_item (tr := ⟨first.tokens,
          ⟨.binding_element, "item", pos, next⟩ :: first.marks⟩) h32 grow hc
          (hd.grow more) (hn.grow more) OptionalNode.none ?_ ?_ ?_
        · exact lo.trans endName.symm.le
        · rw [reply.2, Full.bindingElementFinish_miss]
          simp [endName]
        · rw [reply.1]
          exact ht
      all_goals
        rw [WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
        first | exact reply | (rw [reply]; rfl)
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := reply
    have endValue : v.span.stop = stop := by rw [rel.2.1, rel.1]; rfl
    refine publish_item (tr := ⟨first.tokens ++ tr.tokens,
      ⟨.binding_element, "item", pos, stop⟩ :: (first.marks ++ tr.marks)⟩) h32 grow hc
      (hd.grow more) (hn.grow more) (OptionalNode.some rel) ?_ ?_ ?_
    · exact (lo.trans (advance v stop tr hit)).trans endValue.symm.le
    · rw [hit]
      simp only [Option.getD_some, endValue]
      rfl
    · simp [tokens, ht]

end seedbed_typescript.parser.driver.binding_element
