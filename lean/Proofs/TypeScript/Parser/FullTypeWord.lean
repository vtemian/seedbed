import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadWords
import Proofs.TypeScript.Parser.FullRecord
import Proofs.TypeScript.Lexical.LineBreak
import Spec.TypeScript.Full.TypeKeywordEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.type_word

open Spec.TypeScript

theorem invalid_escape_eq (ctx : Initial.Context) (x : token.Token) :
    invalid_escape (full.project ctx) x.flags =
      ok (!ctx.flags.typeProbe && ((specToken x).flags.fixed || (specToken x).flags.braced)) := by
  cases hp : ctx.flags.typeProbe <;> cases hf : x.flags.fixed <;>
    simp [invalid_escape, full.project, specToken, specFlags, hp, hf]

theorem read_this_type_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_this_type src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .this_type ctx q.pos.val) ⦄ := by
  unfold read_this_type
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_this_type, Full.Read.thisTypeReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := reader.scanned_bounds (x := x) hi.symm
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan, invalid_escape_eq,
        show specTokenKind .KwThis = .kwThis by rfl,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      by_cases hk : (specToken x).kind = .kwThis
      · simp only [ite_eq_left hk]
        by_cases he : (!ctx.flags.typeProbe && ((specToken x).flags.fixed || (specToken x).flags.braced)) = true
        · simp only [ite_eq_left he, WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        · simp only [ite_eq_right he]
          refine primary.record_spec h h32 ?_ rfl
          erw [full.decodeNode, ite_eq_left hb]; rfl
      · simp only [ite_eq_right hk, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_this_type_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_this_type src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .this_type ctx q.pos.val) ⦄ := by
  rw [parse_this_type]
  simpa only [reader.Input.run_plain] using
    read_this_type_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_async_arrow_head_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_async_arrow_head src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .async_arrow_head ctx q.pos.val) ⦄ := by
  unfold read_async_arrow_head
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_async_arrow_head, Full.Read.asyncArrowHeadReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := reader.scanned_bounds (x := x) hi.symm
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan, invalid_escape_eq,
        show specTokenKind .KwAsync = .kwAsync by rfl,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      by_cases hk : (specToken x).kind = .kwAsync
      · simp only [ite_eq_left hk]
        by_cases he : (!ctx.flags.typeProbe && ((specToken x).flags.fixed || (specToken x).flags.braced)) = true
        · simp only [ite_eq_left he, WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        simp only [ite_eq_right he]
        step as ⟨peek, hn⟩
        simp only [specGoal, Full.Read.scan] at hn
        rw [show (specToken x).span.stop = x.span.stop.val by rfl, ← hn]
        cases peek with
        | Err e =>
          rw [WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        | Ok y =>
          simp only [specScan]
          step with token.Token.preceding_line_break_spec y as ⟨b, hl⟩
          subst b
          cases (specToken y).precedingLineBreak
          · simp
            refine primary.record_spec h h32 ?_ rfl
            erw [full.decodeNode, ite_eq_left hb]; rfl
          · simp
            exact ⟨.refl h, rfl, rfl⟩
      · simp only [ite_eq_right hk, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_async_arrow_head_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_async_arrow_head src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .async_arrow_head ctx q.pos.val) ⦄ := by
  rw [parse_async_arrow_head]
  simpa only [reader.Input.run_plain] using
    read_async_arrow_head_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.type_word
