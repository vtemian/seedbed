import Proofs.TypeScript.Parser.DriverControlGate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.control

open Spec.TypeScript

def Entry.word : Entry → token.TokenKind
  | .Case => .KwCase
  | .Default => .KwDefault
  | .Switch => .KwSwitch
  | .Catch => .KwCatch
  | .Finally => .KwFinally
  | .Try => .KwTry

theorem keyword_eq (entry : Entry) : keyword entry = ok entry.word := by
  cases entry <;> rfl

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (entry : Entry)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (owner : Rule) (label : String)
    (rest : Initial.Call Full.Value → Nat → Nat → Initial.Reply Full.Node)
    (cont : ∀ (t : full.Parser) (lead : Lead) (tr : Initial.Derivation),
      Ready src s t lead ctx tr →
      «begin» src t lead entry ⦃ next u => Goal src s lead tr
        (rest (read src lead) lead.start.val lead.q.pos.val) next u ⦄)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    start src s q entry ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.markReply owner label q.pos.val (Initial.bindReply
        (Full.importWord src.spec ctx q.pos.val (specTokenKind entry.word))
        fun kw p => rest (Full.Read.run (Full.incremental Full.driverRules)
          src.spec q.depth.val) kw.span.start p))) next t ⦄ := by
  simp only [start, trace.Trace.checkpoint, keyword_eq, Std.bind_ok]
  apply WP.spec_bind (import_token.take_spec src s q.pos entry.word (.Word q.context) ctx hm h hc)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [import_token.Mode.read] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok span =>
    obtain ⟨kw, _, tr, hit, ⟨hs, rfl, low, _, high⟩, seen⟩ := post
    let lead : Lead := ⟨s.log.live, span.start, {q with pos := span.stop}⟩
    have ready : Ready src s t lead ctx tr :=
      ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, rfl, ext, seen, low, high⟩
    rw [hit, Full.import_bind_hit, show kw.span.start = span.start.val from congrArg Span.start hs]
    apply WP.spec_mono (cont t lead tr ready)
    rintro ⟨k, u⟩ go
    exact Delivers.tagged _ _ _ go quiet

end seedbed_typescript.parser.driver.control
