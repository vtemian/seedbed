import Proofs.TypeScript.Parser.FullAutomatic
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.terminator

open Spec.TypeScript

theorem terminator_spec (s : full.Parser) (pos d : Usize) (x : token.Token) (h : s.log.Valid) :
    terminator s pos d x ⦃ r out => TermPost s r out
      (Full.terminatorReply pos.val d.val (specToken x)) ⦄ := by
  unfold terminator Full.terminatorReply
  split
  next =>
    rw [ite_eq_left (show d.val = 0 by scalar_tac), WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  next =>
    rw [ite_eq_right (show d.val ≠ 0 by scalar_tac)]
    simp only [kind_eq, Std.bind_ok, decide_eq_true_eq,
      show specTokenKind .Semicolon = .semicolon by rfl,
      show specTokenKind x.kind = (specToken x).kind by rfl]
    by_cases hk : (specToken x).kind = .semicolon
    · simp only [ite_eq_left hk, Full.writtenReply]
      exact written_spec h
    · simp only [ite_eq_right hk]
      split
      next =>
        rw [ite_eq_left (show d.val = 1 by scalar_tac), WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      next =>
        rw [ite_eq_right (show d.val ≠ 1 by scalar_tac)]
        exact full.Post.tagged (automatic_spec s pos x h)

theorem parse_for_separator_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    parse_for_separator src s q ⦃ r out => TermPost s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .for_separator ctx q.pos.val) ⦄ := by
  unfold parse_for_separator
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.run_for_separator_step, hm]
    step as ⟨item, hi⟩
    simp only [specGoal] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
        show specTokenKind .Semicolon = .semicolon by rfl,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      by_cases hk : (specToken x).kind = .semicolon
      · simp only [ite_eq_left hk, Full.writtenReply]
        exact written_spec h
      · simp only [ite_eq_right hk, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_terminator_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    parse_terminator src s q ⦃ r out => TermPost s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .terminator ctx q.pos.val) ⦄ := by
  unfold parse_terminator
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.run_terminator_step, hm]
    step as ⟨item, hi⟩
    simp only [specGoal] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      rw [← show q.depth.val = d + 1 from hd]
      exact terminator_spec s q.pos q.depth x h

end seedbed_typescript.parser.terminator
