import Proofs.TypeScript.Parser.FullImportFinish
import Proofs.TypeScript.Parser.FullImportPhase
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.clause

open Spec.TypeScript

theorem clause_body_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (first : token.Token) (phase : Full.ImportPhase) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken first)) :
    clause_body src s q first (full.projectPhase phase) ⦃ r out =>
      full.NodePost (specSource src.src) s r out
        (Full.Read.importClauseBody src.spec ctx q.pos.val q.depth.val (specToken first) phase) ⦄ := by
  unfold clause_body Full.Read.importClauseBody
  conv =>
    lhs
    arg 1
    equals ok (decide (phase = .ordinary)) => cases phase <;> rfl
  simp only [Std.bind_ok, decide_eq_true_eq]
  by_cases ordinary : phase = .ordinary
  · simp only [ite_eq_left ordinary]
    exact clause_finish_spec src s q first.span.start phase ctx hm hc h h32
      (.inr ⟨_, hs, rfl⟩)
  simp only [ite_eq_right ordinary, show (specToken first).span.start = first.span.start.val by rfl,
    show (specToken first).span.stop = first.span.stop.val by rfl]
  step as ⟨saved, eq⟩
  subst saved
  step with trace.Trace.push_entries s.log first h as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  have ext := full.Extends.append_log (s := s) hv ht
  apply WP.spec_bind (clause_finish_spec src { s with log } { q with pos := first.span.stop }
    first.span.start phase ctx hm hc hv h32 (.inl (reader.scanned_bounds hs).1))
  rintro ⟨r, out⟩ ⟨more, post⟩
  have grow := ext.trans more
  cases r with
  | Err e =>
    cases e <;> simp
    case Miss =>
      step with trace.Trace.rollback_entries h grow.2.1 grow.2.2.2 as ⟨l, vl, _, trace⟩
      exact ⟨⟨grow.1, vl, grow.2.2.1, by simp [trace]⟩, trace, by rw [post.2]; rfl⟩
    case TooLarge => exact ⟨grow, post⟩
    all_goals exact ⟨grow, by rw [post]; rfl⟩
  | Ok p =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
    simp
    refine ⟨grow, v, stop, ⟨specToken first :: tr.tokens, tr.marks⟩, ?_, rel, ?_⟩
    · rw [hit]; rfl
    · simp [tokens, ht]

theorem read_import_clause_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_import_clause src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .import_clause ctx q.pos.val) ⦄ := by
  unfold read_import_clause
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_import_clause, Full.Read.importClauseReply]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan, ← hm] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok first =>
      simp only [specScan, hc, read_import_phase_eq src s.mode ctx first hm, Std.bind_ok]
      step as ⟨i, he⟩
      rw [show d = i.val by scalar_tac]
      refine full.Post.tagged ?_
      exact clause_body_spec src s { q with depth := i, context := full.project ctx }
        first _ ctx hm rfl h h32 hi.symm

theorem parse_import_clause_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_import_clause src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .import_clause ctx q.pos.val) ⦄ := by
  rw [parse_import_clause]
  simpa only [reader.Input.run_plain] using
    read_import_clause_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.clause
