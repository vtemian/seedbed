import Proofs.TypeScript.Parser.FullTerminator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.terminator

open Spec.TypeScript

theorem read_do_while_terminator_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    read_do_while_terminator src s q ⦃ r out => TermPost s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .do_while_terminator ctx q.pos.val) ⦄ := by
  unfold read_do_while_terminator
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    step as ⟨d, hd⟩
    have he : q.depth.val = d.val + 1 := by scalar_tac
    rw [he, Full.Read.run_do_while_terminator_step]
    step with read_terminator_spec src s { q with depth := d } ctx hm h as ⟨r, t, hp⟩
    obtain ⟨ext, post⟩ := hp
    cases r with
    | Ok p =>
      obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
      simp only [WP.spec_ok]
      rw [hit]
      exact ⟨ext, v, stop,
        { tr with marks := ⟨.do_while_terminator, "ordinary", q.pos.val, stop⟩ :: tr.marks },
        rfl, rel, tokens⟩
    | Err e =>
      cases e <;> simp only [WP.spec_ok]
      case Miss =>
        rw [post.2, Initial.markReply, Initial.choiceReply, Full.insertedDoWhile]
        exact ⟨ext, _, _, _, rfl, ⟨rfl, rfl⟩, by simp [post.1]⟩
      case TooLarge => exact ⟨ext, post⟩
      all_goals
        refine ⟨ext, ?_⟩
        rw [post]
        rfl

theorem parse_do_while_terminator_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    parse_do_while_terminator src s q ⦃ r out => TermPost s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .do_while_terminator ctx q.pos.val) ⦄ := by
  rw [parse_do_while_terminator]
  simpa only [reader.Input.run_plain] using
    read_do_while_terminator_spec ⟨src, none, none, none⟩ s q ctx hm h

theorem read_type_member_terminator_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    read_type_member_terminator src s q ⦃ r out => TermPost s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .type_member_terminator ctx q.pos.val) ⦄ := by
  unfold read_type_member_terminator
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_type_member_terminator_step, hm]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hx : specTokenKind x.kind = (specToken x).kind := rfl
      have ht : specTokenKind .Comma = .comma := rfl
      simp only [kind_eq, Std.bind_ok, ht, hx, decide_eq_true_eq, specScan]
      by_cases hk : (specToken x).kind = .comma
      · simp only [ite_eq_left hk, Full.writtenReply]
        exact written_spec h
      · simp only [ite_eq_right hk]
        step as ⟨rest, hrest⟩
        rw [show d = rest.val by scalar_tac]
        exact full.Post.tagged (terminator_spec s q.pos rest x h)

theorem parse_type_member_terminator_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    parse_type_member_terminator src s q ⦃ r out => TermPost s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .type_member_terminator ctx q.pos.val) ⦄ := by
  rw [parse_type_member_terminator]
  simpa only [reader.Input.run_plain] using
    read_type_member_terminator_spec ⟨src, none, none, none⟩ s q ctx hm h

end seedbed_typescript.parser.terminator
