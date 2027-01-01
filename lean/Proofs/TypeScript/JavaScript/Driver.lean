import Proofs.TypeScript.Parser.DriverReady
import Spec.TypeScript.JavaScript.Driver
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.javascript

open Spec.TypeScript

theorem javascript_probe_spec (src : Slice U8) (s : Parser) (q : Request) (k : rule.Rule)
    (goal : SourceType) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : driver.EntryContext (specSource src) s (rule.decode k) q.context ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q k goal ⦃ r out =>
      dispatch.CompletePost (driver.EntryRel (specSource src) q.pos.val (rule.decode k)) s r out
        (Initial.run (JavaScript.grammar (.javascript goal.spec)) (specSource src)
          q.depth.val (rule.decode k) ctx q.pos.val) ⦄ := by
  rw [probe_incremental]
  apply WP.spec_mono (driver.Delivers.run (driver.enter_spec ⟨src, none, none, some goal⟩ h32
    q.depth.val s q k ctx rfl hm hc h))
  rintro ⟨r, out⟩ post
  change dispatch.StagePost (driver.EntryRel (specSource src) q.pos.val (rule.decode k)) s r out
    (Full.Read.run (Full.incremental Full.driverRules)
      ⟨specSource src, none, .javascript goal.spec⟩ q.depth.val (rule.decode k) ctx q.pos.val) at post
  rw [JavaScript.driver_run] at post
  have present : (JavaScript.grammar (.javascript goal.spec) (rule.decode k)).isSome = true := by
    rw [JavaScript.grammar, JavaScript.specialize_present]
    exact rule.decode_present k
  exact post.complete (Initial.Ranks.runFrom_never_pending
    (JavaScript.grammar_checked _) q.depth.val none present ctx q.pos.val)

open JavaScript.Angle

def ExpressionView (src : Source) (s : Parser) (r : driver.Reply) (out : Parser)
    (expected : View) : Prop :=
  (r = .Err (.Parse .TooLarge) ∧
    (U32.max < out.nodes.val.length ∨ Usize.max ≤ out.log.slots.val.length)) ∨
  ∃ x n stop tr, r = .Ok x ∧ dispatch.CursorValue src 0 out x n stop ∧
    view (.hit n stop tr) = some expected ∧
    seedbed_typescript.trace.view out.log.entries =
      seedbed_typescript.trace.view s.log.entries ++ tr.observed

private theorem expression_view {src : Source} {s out : Parser} {r : driver.Reply}
    {a : Initial.Reply Full.Node} {expected : View}
    (post : dispatch.CompletePost (dispatch.CursorValue src 0) s r out a)
    (shape : view a = some expected) : ExpressionView src s r out expected := by
  cases a
  case fail => cases shape
  obtain ⟨result, rfl, _, facts⟩ := post
  cases result with
  | Ok x =>
    obtain ⟨_, _, _, hit, rel, tokens⟩ := facts
    cases hit
    exact .inr ⟨x, _, _, _, rfl, rel, shape, tokens⟩
  | Err err =>
    cases err
    case TooLarge => exact .inl ⟨rfl, facts⟩
    case Miss => cases facts.2
    all_goals cases facts

theorem javascript_comparisons_spec (src : Slice U8) (s : Parser) (q : Request) (goal : SourceType)
    (bytes : specSource src = Initial.ascii "f<T>(x)") (pos : q.pos.val = 0)
    (depth : q.depth.val = 96) (hc : q.context = project (.root (specMode s.mode)))
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q (.Node .Expression) goal ⦃ r out =>
      ExpressionView (specSource src) s r out comparisons ⦄ := by
  apply WP.spec_mono (javascript_probe_spec src s q (.Node .Expression) goal
    (.root (specMode s.mode)) rfl hc h h32)
  rintro ⟨r, out⟩ post
  rw [pos, depth] at post
  apply expression_view post
  rw [bytes]
  exact javascript_comparisons goal.spec (specMode s.mode)

theorem typescript_call_spec (src : Slice U8) (s : Parser) (q : Request)
    (bytes : specSource src = Initial.ascii "f<T>(x)") (pos : q.pos.val = 0)
    (depth : q.depth.val = 96) (hc : q.context = project (.root (specMode s.mode)))
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    driver.probe_incremental src s q (.Node .Expression) ⦃ r out =>
      ExpressionView (specSource src) s r out call ⦄ := by
  apply WP.spec_mono (driver.probe_complete_spec src s q (.Node .Expression)
    (.root (specMode s.mode)) rfl hc h h32)
  rintro ⟨r, out⟩ post
  rw [pos, depth] at post
  apply expression_view post
  rw [bytes, ← JavaScript.typescript]
  exact typescript_call (specMode s.mode)

end seedbed_typescript.parser.full.javascript
