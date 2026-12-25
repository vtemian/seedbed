import Proofs.TypeScript.Parser.FullCheckedStop
import Proofs.TypeScript.Parser.FullNames
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jump

open Spec.TypeScript

def LabelRel (src : Source) (pos : Nat) (out : full.Parser) (p : Option full.Parsed)
    (v : Option Full.Node) (stop : Nat) : Prop :=
  match p, v with
  | none, none => stop = pos
  | some p, some v => full.NodeRel src out p v stop
  | _, _ => False

def ValueRel (src : Source) (pos : Nat) (out : full.Parser) (p : Option full.Parsed)
    (v : Option Full.Node) (stop : Nat) : Prop :=
  (pos ≤ stop ∧ stop ≤ src.length) ∧ LabelRel src pos out p v stop

abbrev ValuePost (src : Source) (pos : Nat) := full.Post (ValueRel src pos)

theorem ends_statement_eq (x : token.Token) :
    ends_statement x = ok (Initial.termination .statement 0 (specToken x)).isSome := by
  have toEq {m : Result Bool} {v : Bool} (hr : m ⦃ r => r = v ⦄) : m = ok v := by
    cases m <;> simp_all
  have line := toEq (token.Token.preceding_line_break_spec x)
  have he : (Initial.termination .statement 0 (specToken x)).isSome =
      (decide ((specToken x).kind = .semicolon) || decide ((specToken x).kind = .eof) ||
        decide ((specToken x).kind = .rightBrace) || (specToken x).precedingLineBreak) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Initial.termination_statement_iff, Bool.or_eq_true, decide_eq_true_eq]
    grind
  rw [he]
  simp only [ends_statement, kind_eq, line, Std.bind_ok,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .Semicolon = .semicolon by rfl,
    show specTokenKind .Eof = .eof by rfl,
    show specTokenKind .RightBrace = .rightBrace by rfl]
  cases decide (specTokenKind x.kind = .semicolon) <;>
    cases decide (specTokenKind x.kind = .eof) <;>
    cases decide (specTokenKind x.kind = .rightBrace) <;> rfl

private theorem jump_value_raw (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (keyword : token.TokenKind) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    jump_value src s q keyword ⦃ r out =>
      full.Post (LabelRel (specSource src.src) q.pos.val) s r out
        (Full.Read.jumpValueReply src.spec ctx q.pos.val q.depth.val
          (specTokenKind keyword)) ⦄ := by
  unfold jump_value Full.Read.jumpValueReply
  simp only [kind_eq, Std.bind_ok, decide_eq_true_eq,
    show specTokenKind .KwDebugger = .kwDebugger by rfl]
  by_cases hk : specTokenKind keyword = .kwDebugger
  · simp only [ite_eq_left hk, WP.spec_ok]
    exact ⟨.refl h, _, _, _, rfl, rfl, by simp⟩
  simp only [ite_eq_right hk]
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, ends_statement_eq, Std.bind_ok]
    cases Initial.termination .statement 0 (specToken x) with
    | some term =>
      simp only [Option.isSome_some, show (some term).isNone = false by rfl,
        Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, _, _, _, rfl, rfl, by simp⟩
    | none =>
      simp only [Option.isSome_none, show (none : Option Initial.Terminator).isNone = true by rfl,
        Bool.false_eq_true, ↓reduceIte]
      step with primary.read_label_identifier_spec src s q ctx hm hc h h32 as ⟨r, t, hp⟩
      obtain ⟨ext, post⟩ := hp
      cases r with
      | Ok p =>
        obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
        simp only [WP.spec_ok, hit, Initial.optReply]
        exact ⟨ext, _, _, _, rfl, rel, tokens⟩
      | Err e =>
        cases e <;> simp only [WP.spec_ok]
        case Miss =>
          rw [post.2, Initial.optReply]
          exact ⟨ext, _, _, _, rfl, rfl, by simp [post.1]⟩
        case TooLarge => exact ⟨ext, post⟩
        all_goals
          refine ⟨ext, ?_⟩
          rw [post]
          rfl

theorem jump_value_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (keyword : token.TokenKind) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (le : q.pos.val ≤ (specSource src.src).length) :
    jump_value src s q keyword ⦃ r out => ValuePost (specSource src.src) q.pos.val s r out
      (Full.Read.jumpValueReply src.spec ctx q.pos.val q.depth.val
        (specTokenKind keyword)) ⦄ := by
  apply WP.spec_mono (jump_value_raw src s q keyword ctx hm hc h h32)
  rintro ⟨r, out⟩ ⟨ext, post⟩
  refine ⟨ext, ?_⟩
  cases r with
  | Err e => exact post
  | Ok p =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
    exact ⟨v, stop, tr, hit, ⟨Full.Read.jumpValueReply_bounds le hit, rel⟩, tokens⟩

end seedbed_typescript.parser.jump
