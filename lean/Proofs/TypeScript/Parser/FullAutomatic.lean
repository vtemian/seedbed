import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadTerminator
import Proofs.TypeScript.Parser.FullTermValue
import Proofs.TypeScript.Lexical.LineBreak
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.terminator

open Spec.TypeScript

theorem automatic_spec (s : full.Parser) (pos : Usize) (x : token.Token) (h : s.log.Valid) :
    (do let r ← automatic pos x; ok (r, s)) ⦃ r out => TermPost s r out
      (Full.automaticReply pos.val (Initial.insertion .statement (specToken x))) ⦄ := by
  have toEq {m : Result Bool} {v : Bool} (hr : m ⦃ r => r = v ⦄) : m = ok v := by
    cases m <;> simp_all
  have line := toEq (token.Token.preceding_line_break_spec x)
  simp only [automatic, kind_eq, line, Std.bind_ok, decide_eq_true_eq, Initial.insertion,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .Semicolon = .semicolon by rfl,
    show specTokenKind .Eof = .eof by rfl,
    show specTokenKind .RightBrace = .rightBrace by rfl, reduceCtorEq, or_false, ↓reduceIte]
  by_cases hs : specTokenKind x.kind = .semicolon
  · simp only [ite_eq_left hs, Std.bind_ok, WP.spec_ok]
    exact ⟨.refl h, rfl, rfl⟩
  simp only [ite_eq_right hs]
  by_cases he : specTokenKind x.kind = .eof
  · simp only [ite_eq_left he, Std.bind_ok, WP.spec_ok]
    exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rfl⟩, by simp⟩
  simp only [ite_eq_right he]
  by_cases hb : specTokenKind x.kind = .rightBrace
  · simp only [ite_eq_left hb, Std.bind_ok, WP.spec_ok]
    exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rfl⟩, by simp⟩
  simp only [ite_eq_right hb]
  by_cases hl : (specToken x).precedingLineBreak = true
  · simp only [ite_eq_left hl, Std.bind_ok, WP.spec_ok]
    exact ⟨.refl h, _, _, _, rfl, ⟨rfl, rfl⟩, by simp⟩
  · simp only [ite_eq_right hl, Std.bind_ok, WP.spec_ok]
    exact ⟨.refl h, rfl, rfl⟩

theorem read_automatic_semicolon_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    read_automatic_semicolon src s q ⦃ r out => TermPost s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .automatic_semicolon ctx q.pos.val) ⦄ := by
  unfold read_automatic_semicolon
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_automatic_semicolon_step, hm]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x => exact automatic_spec s q.pos x h

theorem parse_automatic_semicolon_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    parse_automatic_semicolon src s q ⦃ r out => TermPost s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .automatic_semicolon ctx q.pos.val) ⦄ := by
  rw [parse_automatic_semicolon]
  simpa only [reader.Input.run_plain] using
    read_automatic_semicolon_spec ⟨src, none, none, none⟩ s q ctx hm h

end seedbed_typescript.parser.terminator
