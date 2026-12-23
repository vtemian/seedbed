import Proofs.TypeScript.Parser.DriverParameterDefault
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_binding

open Spec.TypeScript
open binding_element (OptionalNode)

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context}
  {mods : Option (Initial.Items Full.Node)} {dots : Option Full.Node}
  {base : Prefix} {binding : Full.Node} {p : full.Parsed}

theorem question_spec (first : Initial.Derivation) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (ih : Children src base.q.depth.val)
    (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : base.Valid (specSource src) s t ctx mods dots)
    (rel : full.NodeRel (specSource src) t p binding p.span.stop.val)
    (le : base.q.pos.val ≤ p.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    question src t base p ⦃ next u => Delivers src (base.q.depth.val + 1) (result src s mods first
      (Full.parameterTail (specSource src) (read src base.q.depth.val) ctx dots binding
        p.span.stop.val)) next u ⦄ := by
  have named := valid.named rel le ext.2.1
  unfold question Full.parameterTail Full.parameterQuestionReply
  apply WP.spec_bind (scanner.scan_correct src p.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    have scan : Initial.scan (specSource src) p.span.stop.val .normal ctx.mode =
        .ok (specToken x) := hs.symm
    simp only [specScan, kind_ne, Std.bind_ok,
      show specTokenKind x.kind = (specToken x).kind by rfl,
      show specTokenKind .Question = .question by rfl]
    by_cases op : (specToken x).kind = .question
    case neg =>
      simp only [ite_eq_right op, ↓reduceIte, annotation, Std.bind_ok, WP.spec_ok, result_prepend]
      exact annotation_spec (first.append {}) h h32 ih hm ext named
        (by simp [ht, Initial.Derivation.append])
    have advance := Initial.scan_progress scan (by rw [op]; decide)
    simp only [ite_eq_left op, Bool.false_eq_true, ↓reduceIte, result_prepend]
    have decode : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
        ⟨x.span, base.q.context, .QuestionToken⟩ =
        some (Full.Node.inContext ctx (specSpan x.span) .questionToken .nil) := by
      rw [full.decodeNode, ite_eq_left (primary.scanned_bounds (x := x) scan), valid.context]
      rfl
    step with primary.record_spec (x := x) (marks := []) ext.2.1 h32 decode rfl as ⟨r, u, answer⟩
    obtain ⟨more, post⟩ := answer
    have grow := ext.trans more
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
      cases e
      case TooLarge => exact post
      case Miss => cases post.2
      all_goals cases post
    | Ok marker =>
      obtain ⟨_, _, _, hit, questionRel, recorded⟩ := post
      cases hit
      have cursor : (specToken x).span.stop = marker.span.stop.val := questionRel.1
      rw [cursor] at advance
      have prior := named.advance more (stop := marker.span.stop) advance.1.le advance.2
      let head : Head :=
        ⟨base.front, { base.q with pos := marker.span.stop }, base.dots, p, some marker⟩
      let last : Initial.Derivation :=
        ⟨[specToken x], [⟨.parameter, "optional", p.span.stop.val, marker.span.stop.val⟩]⟩
      have marked : head.Valid (specSource src) s u ctx mods dots binding
          (some (Full.Node.inContext ctx (specSpan x.span) .questionToken .nil)) :=
        ⟨prior.context, prior.front, prior.rest, prior.nameRel, OptionalNode.some questionRel,
          prior.lo, prior.hi⟩
      simp only [annotation, Std.bind_ok, WP.spec_ok, cursor]
      exact annotation_spec (first.append last) h h32 ih
        (hm.trans (congrArg specMode more.1.symm)) grow marked
        (by simp [recorded, ht, last, Initial.Derivation.append])

end seedbed_typescript.parser.driver.parameter_binding
