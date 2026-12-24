import Proofs.TypeScript.Parser.DriverFuel
import Spec.TypeScript.Full.DriverComplete
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

theorem probe_complete_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (k : rule.Rule) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src) s (rule.decode k) q.context ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q k ⦃ r out =>
      dispatch.CompletePost (EntryRel (specSource src) q.pos.val (rule.decode k)) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val (rule.decode k) ctx q.pos.val) ⦄ :=
  probe_covered_entry Full.driver_covers_grammar src s q k ctx hm hc h h32

theorem probe_never_pending (src : Slice U8) (s : full.Parser) (q : full.Request)
    (k : rule.Rule) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src) s (rule.decode k) q.context ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q k ⦃ r _out => ∀ target, r ≠ .Err (.Pending target) ⦄ := by
  apply WP.spec_mono (probe_complete_spec src s q k ctx hm hc h h32)
  rintro ⟨r, out⟩ post
  exact post.no_pending

theorem probe_full_fuel (src : Slice U8) (s : full.Parser) (q : full.Request)
    (k : rule.Rule) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : EntryContext (specSource src) s (rule.decode k) q.context ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hp : q.pos.val ≤ (specSource src).length) :
    probe_incremental src s q k ⦃ r out => r = .Err (.Parse .Exhausted) ∨
      dispatch.CompletePost (EntryRel (specSource src) q.pos.val (rule.decode k)) s r out
        (Initial.run Full.grammar (specSource src) (Full.ranks.fuel (specSource src))
          (rule.decode k) ctx q.pos.val) ⦄ := by
  apply WP.spec_mono (probe_complete_spec src s q k ctx hm hc h h32)
  rintro ⟨r, out⟩ post
  exact dispatch.CompletePost.outcome (k := k) hp post

end seedbed_typescript.parser.driver
