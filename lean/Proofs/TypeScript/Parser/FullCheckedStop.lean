import Spec.TypeScript.Full.ReadJump
import Proofs.TypeScript.Parser.ParserLogical
import Proofs.TypeScript.Parser.FullTerminator
import Spec.TypeScript.Full.JumpRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jump

open Spec.TypeScript

def StopRel (src : Source) (pos : Nat) (_ : full.Parser) (i : Usize) (v stop : Nat) : Prop :=
  (pos ≤ stop ∧ stop ≤ src.length) ∧ v = i.val ∧ stop = i.val

abbrev StopPost (src : Source) (pos : Nat) := full.Post (StopRel src pos)

private theorem read_checked_stop_raw (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) :
    read_checked_stop src s q ⦃ r out =>
      full.Post (fun _ (i : Usize) (v stop : Nat) => v = i.val ∧ stop = i.val) s r out
        (Full.Read.checkedStopReply src.spec ctx q.pos.val q.depth.val) ⦄ := by
  unfold read_checked_stop Full.Read.checkedStopReply
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan]
    step with terminator.terminator_spec s q.pos q.depth x h as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Ok value =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      rw [hit, Full.checkedTermReply]
      obtain ⟨rfl, rfl⟩ := rel
      cases value <;> simp only [WP.spec_ok]
      all_goals exact ⟨ext, _, _, _, rfl, ⟨rfl, rfl⟩, tokens⟩
    | Err e =>
      cases e
      case Miss =>
        have probe : q.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
        simp only [post.2, Full.checkedTermReply, probe]
        cases ctx.flags.typeProbe
        · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨ext, rfl⟩
        · simp only [↓reduceIte, WP.spec_ok]
          exact ⟨ext, _, _, _, rfl, ⟨rfl, rfl⟩, by simp [post.1]⟩
      all_goals simp only [WP.spec_ok]
      case TooLarge => exact ⟨ext, post⟩
      all_goals
        refine ⟨ext, ?_⟩
        rw [post]
        rfl

theorem read_checked_stop_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (le : q.pos.val ≤ (specSource src.src).length) :
    read_checked_stop src s q ⦃ r out => StopPost (specSource src.src) q.pos.val s r out
      (Full.Read.checkedStopReply src.spec ctx q.pos.val q.depth.val) ⦄ := by
  apply WP.spec_mono (read_checked_stop_raw src s q ctx hm hc h)
  rintro ⟨r, out⟩ ⟨ext, post⟩
  refine ⟨ext, ?_⟩
  cases r with
  | Err e => exact post
  | Ok i =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
    exact ⟨v, stop, tr, hit, ⟨Full.Read.checkedStopReply_bounds le hit, rel⟩, tokens⟩

theorem checked_stop_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (le : q.pos.val ≤ (specSource src).length) :
    checked_stop src s q ⦃ r out => StopPost (specSource src) q.pos.val s r out
      (Full.checkedStopReply (specSource src) ctx q.pos.val q.depth.val) ⦄ := by
  rw [checked_stop]
  simpa only [reader.Input.spec, Option.map_none, Full.Read.checkedStopReply_none] using
    read_checked_stop_spec ⟨src, none⟩ s q ctx hm hc h le

end seedbed_typescript.parser.jump
