import Proofs.TypeScript.Parser.FullNamedItems
import Proofs.TypeScript.Parser.FullNamedFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named_list

open Spec.TypeScript

private theorem finish_committed {src : Full.Read.Input} {ctx : Initial.Context} {importing : Bool}
    {start : Nat} {items : Initial.Items Full.Node} {tr : Initial.Derivation} :
    Initial.prependReply tr (Full.Read.namedFinish src ctx importing start items) ≠ .fail .miss := by
  cases he : Full.Read.namedFinish src ctx importing start items with
  | fail reason =>
    cases reason <;> simp [Initial.prependReply]
    exact Full.Read.namedFinish_committed he
  | hit => simp [Initial.prependReply]

theorem named_list_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (importing : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (answer : Nat → Initial.Reply Full.Node) (hz : answer 0 = .fail .exhausted)
    (hr : ∀ d, answer (d + 1) = Full.Read.namedListReply src.spec ctx q.pos.val d importing) :
    named_list src s q importing ⦃ r out => full.NodePost (specSource src.src) s r out
      (answer q.depth.val) ⦄ := by
  unfold named_list
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac, hz]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, hr, Full.Read.namedListReply]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [hm, ← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok left =>
      have bounds := reader.scanned_bounds (src := specSource src.src) (x := left) hi.symm
      simp only [kind_ne, Std.bind_ok, specScan,
        show (specToken left).kind = specTokenKind left.kind by rfl,
        show specTokenKind .LeftBrace = .leftBrace by rfl]
      by_cases hl : specTokenKind left.kind = .leftBrace
      case neg =>
        simp only [ite_eq_right hl, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i, he⟩
      rw [show d = i.val by scalar_tac]
      step with trace.Trace.push_entries s.log left h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      have ext := full.Extends.append_log (s := s) hv ht
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with named_items_spec src { s with log } { q with pos := left.span.stop, depth := i }
        importing ctx hm hc hv h32 bounds.2 as ⟨r, u, hp⟩
      obtain ⟨more, post⟩ := hp
      have grow := ext.trans more
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        refine ⟨grow, ?_⟩
        cases e
        case Miss => exact False.elim (Full.Read.namedItemsReply_committed post.2)
        case TooLarge => exact post
        all_goals rw [show (specToken left).span.stop = left.span.stop.val by rfl, post]; rfl
      | Ok items =>
        obtain ⟨v, _, tr, hit, rel, tokens⟩ := post
        have span := Full.Read.namedItemsReply_span hit
        have start : left.span.stop.val = items.span.start.val :=
          congrArg Span.start (span.symm.trans rel.span)
        have lo := Nat.le_trans bounds.1 (Nat.le_trans start.le rel.bounds.1)
        simp only [Std.bind_ok, hc, show (specToken left).span.stop = left.span.stop.val by rfl]
        rw [hit]
        refine full.Post.tagged ?_ (by cases importing <;> decide)
        apply WP.spec_mono (finish_list_spec src u ctx importing left.span.start items
          (by rw [grow.1, hm]) grow.2.1 h32 ⟨rfl, rel.2⟩ lo)
        rintro ⟨_, _⟩ finish
        have tail := full.Post.prepend more tokens Full.Read.namedFinish_committed finish
        exact full.Post.prepend ext (by simp [ht]) finish_committed tail

theorem read_named_imports_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_named_imports src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .named_imports ctx q.pos.val) ⦄ :=
  named_list_spec src s q true ctx hm hc h h32
    (fun n => Full.Read.run Full.grammar src.spec n .named_imports ctx q.pos.val) rfl
    (fun d => Full.Read.run_named_imports d)

theorem read_named_exports_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_named_exports src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .named_exports ctx q.pos.val) ⦄ :=
  named_list_spec src s q false ctx hm hc h h32
    (fun n => Full.Read.run Full.grammar src.spec n .named_exports ctx q.pos.val) rfl
    (fun d => Full.Read.run_named_exports d)

theorem parse_named_imports_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_named_imports src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .named_imports ctx q.pos.val) ⦄ := by
  rw [parse_named_imports]
  simpa only [reader.Input.run_plain] using
    read_named_imports_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem parse_named_exports_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_named_exports src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .named_exports ctx q.pos.val) ⦄ := by
  rw [parse_named_exports]
  simpa only [reader.Input.run_plain] using
    read_named_exports_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.named_list
