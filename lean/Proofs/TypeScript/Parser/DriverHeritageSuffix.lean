import Proofs.TypeScript.Parser.DriverHeritagePublish
import Proofs.TypeScript.Parser.DriverCut
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.heritage

open Spec.TypeScript

abbrev calls (src : Slice U8) (q : full.Request) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val

variable {src : Slice U8} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {left : full.Parsed} {node : Full.Node} {first : Initial.Derivation}

private theorem after_types_spec (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ext : full.Extends s t) (hc : q.context = full.project ctx)
    (rel : full.NodeRel (specSource src) t left node left.span.stop.val)
    (plain : node.kind ≠ .expressionWithTypeArguments)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
      (calls src q .type_arguments ctx left.span.stop.val)) :
    after_types u q s.log.live left r ⦃ next out => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Initial.bindReply (Initial.optReply left.span.stop.val
          (calls src q .type_arguments ctx left.span.stop.val)) fun types stop =>
            .hit (node.heritageBase ctx types stop) stop {}))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      rw [after_types]
      exact pending_spec h grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, Initial.bindReply_pure]
        simp only [after_types, Initial.prependReply, Initial.Derivation.append, List.append_nil]
        exact wrap_spec (first := first) left.span.stop h32 grow hc (rel.grow more) plain
          .absent (Nat.le_refl _) (left_bounds rel).2 (by rw [post.1, ht])
      all_goals
        simp only [after_types, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, ⟨span, items, rfl, result⟩, seen⟩ := post
    have le := (Initial.run_hit_le hit).trans result.cursor.le
    rw [hit, result.cursor]
    simp only [after_types, Initial.optReply, Initial.bindReply, Initial.prependReply,
      Initial.Derivation.append, List.append_nil]
    exact wrap_spec (first := first.append tr) (args := some value) span.stop h32 grow hc
      (rel.grow more) plain (.present result.inner.2) le result.bound
      (by simp [seen, ht, Initial.Derivation.append])

theorem suffix_spec (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ext : full.Extends s t) (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (ih : Children src q.depth.val)
    (rel : full.NodeRel (specSource src) t left node left.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    suffix src t q s.log.live left ⦃ next u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.heritageBaseReply (specSource src)
        ctx left.span.stop.val (calls src q) node))) next u ⦄ := by
  rw [suffix, Full.heritageBaseReply]
  apply WP.spec_bind (instantiated_spec rel.2.2)
  intro found eq
  rw [eq]
  by_cases same : node.kind = .expressionWithTypeArguments
  · have no : (node.kind != .expressionWithTypeArguments) = false := by simp [same]
    simp only [decide_eq_true_eq, ite_eq_left same, no, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, _, _, _, rfl, ⟨left, rfl, rel⟩, ?_⟩
    simp [ht, Initial.Derivation.append]
  have yes : (node.kind != .expressionWithTypeArguments) = true := by simp [same]
  simp only [decide_eq_true_eq, ite_eq_right same, ite_eq_left yes, Full.heritageFallback]
  apply WP.spec_bind (scanner.scan_correct src left.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Less = .less by rfl]
    by_cases angle : specTokenKind x.kind = .less
    case neg =>
      simp only [ite_eq_right angle, ↓reduceIte, Initial.optReply, Initial.bindReply_pure,
        Initial.prependReply, Initial.Derivation.append, List.append_nil]
      exact wrap_spec left.span.stop h32 ext hc rel same .absent (Nat.le_refl _) (left_bounds rel).2 ht
    simp only [ite_eq_left angle, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    let child := {q with pos := left.span.stop}
    apply Delivers.call (Nat.lt_succ_self _)
      (ih t child (.Delimited .TypeArguments) ctx rfl hm hc ext.2.1)
    intro r out post
    simp only [driver.resume, resume_type, resume]
    exact after_types_spec h h32 ext hc rel same ht out r post

end seedbed_typescript.parser.driver.heritage
