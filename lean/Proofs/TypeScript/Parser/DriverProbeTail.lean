import Proofs.TypeScript.Parser.DriverProbeNext
import Proofs.TypeScript.Parser.DriverPrefix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

private theorem tail_fuel (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (fuel : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.depth.val)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (saved : head.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items) (ht : groups.recorded s t first)
    (bound : (specSource src).length - items.span.stop < fuel) :
    (do let k ← next head; ok (k, t)) ⦃ k u => Goal src head
      (relatedPost (dispatch.DelimitedValue (specSource src)) s (Initial.prependReply first
        (Full.probeParameterTail (specSource src) head.depth.val Full.driverRules ctx
          head.start.val items fuel))) k u ⦄ := by
  induction fuel generalizing t head items first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
    have hi : items.span.stop ≤ (specSource src).length := by rw [cursor]; exact valid.rel.bounds.2
    have readEq : Full.probeParameterRead (specSource src) head.depth.val Full.driverRules
        ctx items.span.stop = read src head ctx := by unfold read; rw [cursor]
    rw [Full.probeParameterTail_succ hi fuel, readEq]
    apply Loop.next_spec (ctx := ctx) (items := items)
    refine ⟨mode, hc, ext.2.1, h32, ih, valid, ?_, ?_, ?_, ?_⟩
    · intro u more tokens miss
      rw [miss]
      have grow := ext.trans more
      have mode' := mode.trans (congrArg specMode more.1.symm)
      apply WP.spec_mono (close_spec src u head ctx mode' grow.2.1 valid.lo (valid.grow more).rel)
      rintro ⟨k, out⟩ ⟨r, rfl, result⟩
      apply Delivers.done
      exact dispatch.StagePost.prepend (first := first) grow (by rw [tokens]; exact ht)
        Full.probeParameterFinish_committed Full.probeParameterFinish_settled result
    · intro u e more ne reply
      apply Delivers.done
      refine ⟨ext.trans more, ?_⟩
      cases e
      case Miss => exact False.elim (ne rfl)
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
    · intro u target more issue
      have grow := ext.trans more
      rw [saved, pending]
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨ok, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, ok, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [issue]; rfl⟩
    · intro u after entry stop tr more tokens hit rel
      obtain ⟨saved', start', depth', context', _, stop', valid'⟩ := rel
      have remaining := Full.probeParameterRead_remaining hi bound (readEq.trans hit)
      have child : Children src after.depth.val := by rw [depth']; exact ih
      have go := recur u after (Full.pushProbeParameter items entry stop) (first.append tr)
        child (context'.trans hc) (saved'.trans saved) (ext.trans more) valid'
        (groups.recorded_append ht tokens) (by rw [stop']; exact remaining)
      rw [hit]
      simp only [Full.prependReply_append]
      unfold Goal at go
      rw [depth', start'] at go
      exact go

theorem tail_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.depth.val)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (_probe : ctx.flags.typeProbe = true) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    (do let k ← next head; ok (k, t)) ⦃ k u => Delivers src (head.depth.val + 1)
      (relatedPost (dispatch.DelimitedValue (specSource src)) s (Initial.prependReply first
        (Full.probeParameterTail (specSource src) head.depth.val Full.driverRules ctx
          head.start.val items ((specSource src).length - items.span.stop + 1)))) k u ⦄ :=
  tail_fuel src s t head ctx items first _ h h32 ih hm hc saved ext valid ht (Nat.lt_succ_self _)

end seedbed_typescript.parser.driver.parameter_probe
