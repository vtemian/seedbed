import Proofs.TypeScript.Parser.Driver
import Spec.TypeScript.Full.DriverClosure
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

theorem rule.decode_present (k : rule.Rule) : (Full.grammar (rule.decode k)).isSome = true := by
  rw [← rule.encode_available, rule.encode_decode]
  rfl

namespace dispatch

def liftParsed {A : Type} : core.result.Result A error.ParseError → core.result.Result A StageError
  | .Ok value => .Ok value
  | .Err issue => .Err (.Parse issue)

def CompletePost {A B : Type} (rel : full.Parser → A → B → Nat → Prop)
    (s : full.Parser) (r : core.result.Result A StageError) (out : full.Parser)
    (answer : Initial.Reply B) : Prop :=
  ∃ result, r = liftParsed result ∧ full.Post rel s result out answer

variable {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
  {s t : full.Parser} {r : core.result.Result A StageError} {a : Initial.Reply B}

theorem StagePost.complete (post : StagePost rel s r t a) (ok : Initial.NeverPending a) :
    CompletePost rel s r t a := by
  cases r with
  | Ok x => exact ⟨.Ok x, rfl, post⟩
  | Err err =>
    cases err with
    | Parse e => exact ⟨.Err e, rfl, post⟩
    | Pending d => exact False.elim (ok.ne (rule.decode d) post.2.2)

theorem CompletePost.no_pending (post : CompletePost rel s r t a) (target : rule.Rule) :
    r ≠ .Err (.Pending target) := by
  obtain ⟨result, rfl, _⟩ := post
  cases result <;> intro eq <;> cases eq

theorem CompletePost.stage (post : CompletePost rel s r t a) : StagePost rel s r t a := by
  obtain ⟨result, rfl, h⟩ := post
  cases result <;> exact h

end dispatch

namespace driver

theorem probe_closed_entry (closed : Initial.Graph.closed Full.grammar
      (Full.activeRules Full.driverRules) = true)
    (src : Slice U8) (s : full.Parser) (q : full.Request) (k : rule.Rule)
    (ctx : Initial.Context) (active : Full.activeRules Full.driverRules (rule.decode k) = true)
    (hm : ctx.mode = specMode s.mode) (hc : EntryContext (specSource src) s (rule.decode k) q.context ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q k ⦃ r out =>
      dispatch.CompletePost (EntryRel (specSource src) q.pos.val (rule.decode k)) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val (rule.decode k) ctx q.pos.val) ⦄ := by
  rw [probe_incremental]
  apply WP.spec_mono (Delivers.run (enter_spec ⟨src, none, none, none⟩ h32 q.depth.val s q k ctx rfl hm hc h))
  rintro ⟨r, out⟩ post
  change Answer ⟨src, none, none, none⟩ s q k ctx r out at post
  unfold Answer at post
  rw [reader.Input.run_plain, Initial.run, Full.runFrom_incremental_closed closed active] at post
  exact post.complete (Full.grammar_never_pending (rule.decode_present k))

theorem probe_covered_entry (covers : Full.CoversGrammar Full.driverRules)
    (src : Slice U8) (s : full.Parser) (q : full.Request) (k : rule.Rule)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : EntryContext (specSource src) s (rule.decode k) q.context ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    probe_incremental src s q k ⦃ r out =>
      dispatch.CompletePost (EntryRel (specSource src) q.pos.val (rule.decode k)) s r out
        (Initial.run Full.grammar (specSource src) q.depth.val (rule.decode k) ctx q.pos.val) ⦄ :=
  probe_closed_entry covers.closed src s q k ctx
    ((covers _).trans (rule.decode_present k)) hm hc h h32

end driver
end seedbed_typescript.parser
