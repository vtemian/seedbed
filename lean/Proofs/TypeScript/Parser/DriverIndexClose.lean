import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.DriverList
import Spec.TypeScript.Full.IndexParametersRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.comma

open Spec.TypeScript
open list (Head)

theorem index_close_spec (src : Slice U8) (t : full.Parser) (head : Head) (ctx : Initial.Context)
    {v : Initial.Items Full.Node} (hm : ctx.mode = specMode t.mode) (h : t.log.Valid)
    (hc : head.context = full.project ctx) (lo : head.start.val ≤ head.items.span.start.val)
    (rel : full.ItemsRel (specSource src) t head.items v head.items.span.stop.val) :
    index_close src t head ⦃ next out => ∃ r, next = .Done r ∧
      dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r out
        (Full.indexFinish (specSource src) ctx head.start.val v) ⦄ := by
  have stop : v.span.stop = head.items.span.stop.val := congrArg Span.stop rel.span
  have probe : head.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
  rw [index_close, Full.indexFinish, stop, probe]
  apply WP.spec_bind (type_close.read_spec src t head.items.span.stop .RightBracket ctx hm h rel.bounds.2)
  rintro ⟨r, out⟩ ⟨ext, post⟩
  have spec : specTokenKind .RightBracket = .rightBracket := rfl
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok]
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    case TooLarge => exact ⟨_, rfl, ext, post⟩
    all_goals
      refine ⟨_, rfl, ext, ?_⟩
      rw [spec] at post
      rw [post]
      rfl
  | Ok ending =>
    obtain ⟨right, _, tr, hit, ⟨span, rfl, advance, bound⟩, seen⟩ := post
    rw [spec] at hit
    erw [hit, WP.spec_ok]
    refine ⟨_, rfl, ext, _, _, tr, rfl, ⟨_, _, rfl, ?_⟩, seen⟩
    exact ⟨rfl, by simp [specSpan, span], lo, advance, bound, rel.grow ext.2.2.1⟩

end seedbed_typescript.parser.driver.comma
