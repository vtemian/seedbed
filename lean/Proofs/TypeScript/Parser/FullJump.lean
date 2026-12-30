import Proofs.TypeScript.Parser.FullJumpValue
import Proofs.TypeScript.Parser.FullJumpPush
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jump

open Spec.TypeScript

private theorem label_parts {src : Source} {pos : Usize} {t : full.Parser}
    {v : Option full.Parsed} {value : Option Full.Node} {next : Nat}
    : LabelRel src pos.val t v value next →
    ∃ (p : Usize) (id : Option full.NodeId),
      (match v with
      | none => ok (pos, none)
      | some x => ok (x.span.stop, some x.id)) = ok (p, id) ∧ next = p.val ∧
      ∀ u, full.Extends t u → full.resolveOptional (full.decode src u.nodes.val) id = some value := by
  intro rel
  cases v <;> cases value
  · exact ⟨pos, none, rfl, rel, fun _ _ => rfl⟩
  · exact False.elim rel
  · exact False.elim rel
  · refine ⟨_, _, rfl, rel.1, ?_⟩
    intro u ext
    have hm := (full.NodeRel.grow rel ext).2.2
    unfold full.Means at hm
    simp [full.resolveOptional, hm]

private theorem jump_kind (u : full.Parser) (keyword : token.TokenKind) (id : Option full.NodeId) :
    (if specTokenKind keyword = .kwBreak then ok (u, full.Kind.BreakStatement id)
     else do
       let k ← if specTokenKind keyword = .kwContinue then ok (full.Kind.ContinueStatement id)
         else ok full.Kind.DebuggerStatement
       ok (u, k)) = ok (u, jumpKind keyword id) := by
  by_cases hb : specTokenKind keyword = .kwBreak
  · simp [jumpKind, hb]
  by_cases hc : specTokenKind keyword = .kwContinue <;> simp [jumpKind, hb, hc]

theorem jump_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (keyword : token.TokenKind) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (answer : Nat → Initial.Reply Full.Node) (hz : answer 0 = .fail .exhausted)
    (hr : ∀ d, answer (d + 1) =
      Full.Read.jumpReply src.spec ctx q.pos.val d (specTokenKind keyword)) :
    jump src s q keyword ⦃ r' out => full.NodePost (specSource src.src) s r' out
      (answer q.depth.val) ⦄ := by
  unfold jump
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac, hz]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, hr, Full.Read.jumpReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok kw =>
      have bounds := reader.scanned_bounds (src := specSource src.src) (x := kw) hi.symm
      simp only [specScan, kind_ne, Std.bind_ok, type_word.invalid_escape_eq,
        show (specToken kw).kind = specTokenKind kw.kind by rfl]
      by_cases hk : specTokenKind kw.kind = specTokenKind keyword
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      by_cases bad : (!ctx.flags.typeProbe &&
        ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
      · simp only [ite_eq_left bad, WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      simp only [ite_eq_right bad]
      step as ⟨i, hi⟩
      rw [show d = i.val by scalar_tac]
      step with trace.Trace.push_entries s.log kw h as ⟨r, l, hl⟩
      rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      have ext := full.Extends.append_log (s := s) hv ht
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        show (specToken kw).span.stop = kw.span.stop.val by rfl]
      step with jump_value_spec src { s with log := l } ⟨kw.span.stop, i, full.project ctx⟩
        keyword ctx hm rfl hv h32 bounds.2 as ⟨rv, t, hp⟩
      obtain ⟨more, post⟩ := hp
      have grow := ext.trans more
      cases rv with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        refine ⟨grow, ?_⟩
        cases e
        case Miss => exact False.elim (Full.Read.jumpValueReply_committed post.2)
        case TooLarge => exact post
        all_goals rw [post]; rfl
      | Ok v =>
        obtain ⟨value, next, first, hit, ⟨vb, rel⟩, toks⟩ := post
        obtain ⟨pos, id, he, eq, resolved⟩ := label_parts (pos := kw.span.stop) rel
        rw [hit]
        simp only [Std.bind_ok, eq]
        cases v <;> simp only [Result.ok.injEq, Prod.mk.injEq] at he
        all_goals
          obtain ⟨hp, hid⟩ := he
          simp only [Std.bind_ok, hp, hid]
          step with read_checked_stop_spec src t ⟨pos, i, full.project ctx⟩ ctx (by rw [grow.1, hm])
            rfl grow.2.1 (by rw [← eq]; exact vb.2) as ⟨rs, u, hp⟩
          obtain ⟨more', post⟩ := hp
          cases rs with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            refine ⟨grow.trans more', ?_⟩
            cases e
            case Miss => exact False.elim (Full.Read.checkedStopReply_committed post.2)
            case TooLarge => exact post
            all_goals rw [post]; rfl
          | Ok j =>
            obtain ⟨_, _, last, hitEnd, ⟨sb, rfl, rfl⟩, tokens⟩ := post
            rw [hitEnd, Full.jumpFinish]
            simp only [Std.bind_ok, kind_eq, decide_eq_true_eq,
              show specTokenKind .KwBreak = .kwBreak by rfl,
              show specTokenKind .KwContinue = .kwContinue by rfl, jump_kind]
            refine push_jump_spec (k := keyword) (ctx := ctx) (grow.trans more') h32
              ⟨bounds.1.trans (vb.1.trans (eq.symm ▸ sb.1)), sb.2⟩ (resolved u more') ?_
            have quiet : Full.jumpRule (specTokenKind keyword) ≠ .left_hand_side ∧
                Full.jumpRule (specTokenKind keyword) ≠ .import_type := by
              unfold Full.jumpRule
              split <;> first | decide | split <;> decide
            simp [tokens, toks, ht, Initial.Derivation.append, quiet.1, quiet.2]

theorem read_break_statement_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_break_statement src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .break_statement ctx q.pos.val) ⦄ :=
  jump_spec src s q .KwBreak ctx hm hc h h32
    (fun n => Full.Read.run Full.grammar src.spec n .break_statement ctx q.pos.val) rfl
    (fun d => Full.Read.run_break_statement d)

theorem read_continue_statement_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_continue_statement src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .continue_statement ctx q.pos.val) ⦄ :=
  jump_spec src s q .KwContinue ctx hm hc h h32
    (fun n => Full.Read.run Full.grammar src.spec n .continue_statement ctx q.pos.val) rfl
    (fun d => Full.Read.run_continue_statement d)

theorem read_debugger_statement_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_debugger_statement src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .debugger_statement ctx q.pos.val) ⦄ :=
  jump_spec src s q .KwDebugger ctx hm hc h h32
    (fun n => Full.Read.run Full.grammar src.spec n .debugger_statement ctx q.pos.val) rfl
    (fun d => Full.Read.run_debugger_statement d)

theorem parse_break_statement_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_break_statement src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .break_statement ctx q.pos.val) ⦄ := by
  rw [parse_break_statement]
  simpa only [reader.Input.run_plain] using
    read_break_statement_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem parse_continue_statement_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_continue_statement src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .continue_statement ctx q.pos.val) ⦄ := by
  rw [parse_continue_statement]
  simpa only [reader.Input.run_plain] using
    read_continue_statement_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem parse_debugger_statement_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_debugger_statement src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .debugger_statement ctx q.pos.val) ⦄ := by
  rw [parse_debugger_statement]
  simpa only [reader.Input.run_plain] using
    read_debugger_statement_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.jump
