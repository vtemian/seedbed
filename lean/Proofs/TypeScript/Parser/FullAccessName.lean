import Proofs.TypeScript.Parser.FullNames
import Proofs.TypeScript.Lexical.LineBreak
import Spec.TypeScript.Full.ReadNamedEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named

open Spec.TypeScript

private theorem bool_ok {m : Result Bool} {v : Bool} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  cases m <;> simp_all

theorem property_word_eq (x : token.Token) :
    property_word x.kind = ok (Full.propertyWord (specToken x)) := by
  have role : name_role.NameRole.Property.accepts x.kind =
      ok (Initial.NameRole.property.accepts (specTokenKind x.kind)) :=
    bool_ok (name_role.NameRole.accepts_spec .Property x.kind)
  have eq (a b : TokenKind) : decide (a = b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [property_word, Full.propertyWord, kind_eq, role, Std.bind_ok, eq,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl]
  cases (specTokenKind x.kind == .privateIdentifier) <;> rfl

theorem record_property_spec (src : Source) (s : full.Parser) (ctx : Initial.Context)
    (pos : Nat) (x : token.Token) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length) :
    record_property s (full.project ctx) x ⦃ r out => full.NodePost src s r out
      (Full.propertyHit ctx pos (specToken x)) ⦄ := by
  simp only [record_property, Full.propertyHit, kind_eq, Std.bind_ok, decide_eq_true_eq,
    show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl,
    show specTokenKind x.kind = (specToken x).kind by rfl]
  by_cases hk : (specToken x).kind = .privateIdentifier
  · simp only [ite_eq_left hk]
    refine primary.record_spec h h32 ?_ rfl
    rw [full.decodeNode, ite_eq_left hb]
    rfl
  · simp only [ite_eq_right hk]
    refine primary.record_spec h h32 ?_ rfl
    rw [full.decodeNode, ite_eq_left hb]
    rfl

theorem read_property_access_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_property_access src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .property_access ctx q.pos.val) ⦄ := by
  unfold read_property_access
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_property_access, Full.Read.propertyAccessReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := reader.scanned_bounds (src := specSource src.src) (x := x) hi.symm
      have hit := record_property_spec (specSource src.src) s ctx q.pos.val x h h32 hb
      by_cases ho : q.depth = 1#usize
      · simp only [specScan, ite_eq_left ho, ite_eq_left (show d = 0 by scalar_tac), WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      simp only [specScan, ite_eq_right ho, ite_eq_right (show d ≠ 0 by scalar_tac),
        property_word_eq, Std.bind_ok]
      by_cases hw : Full.propertyWord (specToken x) = true
      · simp only [ite_eq_left hw, Full.Read.propertyLook]
        step with token.Token.preceding_line_break_spec x as ⟨b, hl⟩
        subst b
        by_cases hb' : (specToken x).precedingLineBreak = true
        · simp only [ite_eq_left hb']
          step as ⟨peek, hn⟩
          simp only [specGoal, Full.Read.scan] at hn
          rw [hm, show (specToken x).span.stop = x.span.stop.val by rfl, ← hn]
          cases peek with
          | Err e =>
            rw [WP.spec_ok]
            exact ⟨.refl h, rfl⟩
          | Ok y =>
            simp only [specScan, bool_ok (token.Token.preceding_line_break_spec y),
              Std.bind_ok]
            cases (specToken y).precedingLineBreak <;> cases Full.propertyWord (specToken y) <;> simp
            all_goals first | exact hit | exact ⟨.refl h, rfl, rfl⟩
        · simp only [ite_eq_right hb']
          exact hit
      · simp only [ite_eq_right hw, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem parse_property_access_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_property_access src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .property_access ctx q.pos.val) ⦄ := by
  rw [parse_property_access]
  simpa only [reader.Input.run_plain] using
    read_property_access_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.named
