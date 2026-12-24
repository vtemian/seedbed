import Spec.TypeScript.Full.ReadModifierFollow
import Proofs.TypeScript.Parser.ParserLogical
import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.Full.ModifierFollow
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.modifier

open Spec.TypeScript

private theorem normal_scan (src : reader.Input) (pos : Usize) (mode : token.Mode) :
    ∃ r, reader.scan src pos .Normal mode = ok r ∧
      specScan r = Initial.Doc.Reader.scan ⟨specMode mode, src.spec.entry⟩ src.spec.bytes pos.val .normal := by
  exact file.result_of_spec (reader.scan_spec src pos .Normal mode)

private theorem line_break_eq (x : token.Token) :
    x.preceding_line_break = ok (specToken x).precedingLineBreak := by
  have toEq {m : Result Bool} {v : Bool} (hr : m ⦃ r => r = v ⦄) : m = ok v := by
    cases m <;> simp_all
  exact toEq (token.Token.preceding_line_break_spec x)

private theorem kind_bool (a b : TokenKind) : decide (a = b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem can_follow_modifier_eq (x : token.Token) :
    can_follow_modifier x.kind = ok (Full.canFollowModifier (specToken x)) := by
  simp only [can_follow_modifier, named.property_word_eq, Std.bind_ok, Full.canFollowModifier,
    show (specToken x).kind = specTokenKind x.kind by rfl]
  cases Full.propertyWord (specToken x)
  · cases x.kind <;> rfl
  · rfl

private theorem can_follow_export_eq (x : token.Token) :
    can_follow_export x.kind = ok (Full.canFollowExport (specToken x)) := by
  simp only [can_follow_export, can_follow_modifier_eq, Full.canFollowExport, kind_eq,
    kind_ne, Std.bind_ok, show (specToken x).kind = specTokenKind x.kind by rfl]
  cases x.kind <;> rfl

private theorem same_line_eq (src : reader.Input) (pos : Usize) (mode : token.Mode)
    (k : token.TokenKind) :
    same_line src pos mode k =
      ok (Full.Read.sameLineAhead src.spec pos.val (specMode mode) (specTokenKind k)) := by
  obtain ⟨item, hi, hs⟩ := normal_scan src pos mode
  rw [same_line, hi, Full.Read.sameLineAhead, ← hs]
  cases item with
  | Err => simp only [Std.bind_ok, specScan]
  | Ok x =>
    simp only [specScan, line_break_eq, Std.bind_ok, kind_eq, kind_bool,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases (specToken x).precedingLineBreak <;> rfl

private theorem is_default_target_eq (k : token.TokenKind) :
    is_default_target k = ok (Full.isDefaultTarget (specTokenKind k)) := by
  cases k <;> rfl

theorem read_default_follows_eq (src : reader.Input) (pos : Usize) (mode : token.Mode) :
    read_default_follows src pos mode = ok (Full.Read.defaultAhead src.spec pos.val (specMode mode)) := by
  obtain ⟨item, hi, hs⟩ := normal_scan src pos mode
  rw [read_default_follows, hi, Full.Read.defaultAhead, ← hs]
  cases item with
  | Err => simp only [Std.bind_ok, specScan]
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq, same_line_eq, is_default_target_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwAbstract = .kwAbstract by rfl,
      show specTokenKind .KwAsync = .kwAsync by rfl]
    by_cases ha : specTokenKind x.kind = .kwAbstract
    · simp only [ite_eq_left ha]; rfl
    simp only [ite_eq_right ha]
    by_cases hf : specTokenKind x.kind = .kwAsync
    · simp only [ite_eq_left hf]; rfl
    · simp only [ite_eq_right hf]

private theorem export_follows_eq (src : reader.Input) (pos : Usize) (mode : token.Mode) :
    export_follows src pos mode = ok (Full.Read.exportAhead src.spec pos.val (specMode mode)) := by
  obtain ⟨item, hi, hs⟩ := normal_scan src pos mode
  rw [export_follows, hi, Full.Read.exportAhead, ← hs]
  cases item with
  | Err => simp only [Std.bind_ok, specScan]
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq, read_default_follows_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show (specToken x).span.stop = x.span.stop.val by rfl,
      show specTokenKind .KwDefault = .kwDefault by rfl,
      show specTokenKind .KwType = .kwType by rfl]
    by_cases hd : specTokenKind x.kind = .kwDefault
    · simp only [ite_eq_left hd]
    simp only [ite_eq_right hd]
    by_cases ht : specTokenKind x.kind = .kwType
    · obtain ⟨second, hr, hn⟩ := normal_scan src x.span.stop mode
      simp only [ite_eq_left ht]
      rw [hr, ← hn]
      cases second with
      | Err => simp only [Std.bind_ok, specScan]
      | Ok y => simp only [Std.bind_ok, specScan, can_follow_export_eq]
    · simp only [ite_eq_right ht]
      exact can_follow_export_eq x

theorem modifier_follows_eq (src : reader.Input) (pos : Usize) (mode : token.Mode)
    (ctx : Initial.Context) (k : token.TokenKind) (hm : ctx.mode = specMode mode) :
    modifier_follows src pos mode (full.project ctx) k =
      ok (Full.Read.modifierAhead src.spec ctx pos.val (specTokenKind k)) := by
  simp only [modifier_follows, Full.Read.modifierAhead, kind_eq k, Std.bind_ok, decide_eq_true_eq,
    read_default_follows_eq, export_follows_eq, hm, show specTokenKind .KwDefault = .kwDefault by rfl,
    show specTokenKind .KwExport = .kwExport by rfl,
    show specTokenKind .KwConst = .kwConst by rfl, show specTokenKind .KwStatic = .kwStatic by rfl]
  by_cases hd : specTokenKind k = .kwDefault
  · simp only [ite_eq_left hd]
  simp only [ite_eq_right hd]
  by_cases he : specTokenKind k = .kwExport
  · simp only [ite_eq_left he]
  simp only [ite_eq_right he]
  obtain ⟨item, hi, hs⟩ := normal_scan src pos mode
  rw [hi, ← hs]
  cases item with
  | Err => simp only [Std.bind_ok, specScan]
  | Ok x =>
    simp only [specScan, line_break_eq, can_follow_static, can_follow_modifier_eq, kind_eq, kind_bool, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftBrace = .leftBrace by rfl,
      show specTokenKind .KwEnum = .kwEnum by rfl,
      show (full.project ctx).permit_const_modifier = ctx.flags.permitConstModifier by rfl,
      show (full.project ctx).stop_at_static_block = ctx.flags.stopAtStaticBlock by rfl]
    by_cases hc : specTokenKind k = .kwConst
    · simp only [ite_eq_left hc, Full.constFollows]
      cases ctx.flags.permitConstModifier <;> cases (specToken x).precedingLineBreak <;> rfl
    simp only [ite_eq_right hc]
    by_cases ht : specTokenKind k = .kwStatic
    · simp only [ite_eq_left ht]
      cases Full.canFollowModifier (specToken x) <;> cases ctx.flags.stopAtStaticBlock <;> simp
    · simp only [ite_eq_right ht]
      cases (specToken x).precedingLineBreak <;> rfl

theorem default_follows_eq (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    default_follows src pos mode = ok (Full.defaultAhead (specSource src) pos.val (specMode mode)) := by
  rw [default_follows, read_default_follows_eq]
  change ok (Full.Read.defaultAhead ⟨specSource src, none⟩ pos.val (specMode mode)) = _
  rw [Full.Read.defaultAhead_none]

end seedbed_typescript.parser.modifier
