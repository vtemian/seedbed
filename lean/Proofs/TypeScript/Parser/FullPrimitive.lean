import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadWords
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.type_word

open Spec.TypeScript

theorem primitive_kind_eq (k : token.TokenKind) :
    primitive_kind k = ok (Full.primitiveSelect (specTokenKind k)).isSome := by
  cases k <;> rfl

private theorem finish_primitive {src : Source} {s : full.Parser} {ctx : Initial.Context}
    {x : token.Token} {entry : Full.Leaf .keyword_type} {pos : Nat}
    (hs : Full.primitiveSelect (specTokenKind x.kind) = some entry)
    (hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    (if !ctx.flags.typeProbe && ((specToken x).flags.fixed || (specToken x).flags.braced) then
      ok (core.result.Result.Err (error.ParseError.SyntaxError x.span.start), s)
    else primary.record s (full.project ctx) x (.KeywordType x.kind)) ⦃ r out =>
      full.NodePost src s r out
        (if !ctx.flags.typeProbe && ((specToken x).flags.fixed || (specToken x).flags.braced)
         then .fail (.syntaxError (specToken x).span.start)
         else entry.hit ctx pos (specToken x)) ⦄ := by
  split
  · rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  · refine primary.record_spec (v := .inContext ctx (specSpan x.span)
      entry.kind (entry.fields (specToken x))) h h32 ?_ rfl
    rw [full.decodeNode, ite_eq_left hb]
    exact Full.primitiveSelect_node hs (specToken x) (full.fullFlags (full.project ctx))

theorem read_keyword_type_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_keyword_type src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .keyword_type ctx q.pos.val) ⦄ := by
  unfold read_keyword_type
  split
  next he =>
    have zero : q.depth.val = 0 := by scalar_tac
    rw [zero, WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  next he =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_keyword_type_select, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := reader.scanned_bounds (x := x) hi.symm
      have hx : (specToken x).kind = specTokenKind x.kind := rfl
      simp only [specScan, hx, primitive_kind_eq, Std.bind_ok]
      cases hs : Full.primitiveSelect (specTokenKind x.kind) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      | some entry =>
        simp only [Option.isSome_some, ↓reduceIte, Full.Read.keywordReply,
          kind_ne, show specTokenKind .KwVoid = .kwVoid by rfl, invalid_escape_eq, Std.bind_ok,
          bne_iff_ne]
        by_cases hv : specTokenKind x.kind = .kwVoid
        · simp only [ite_eq_left hv, Bool.false_eq_true, ite_eq_right (not_not.mpr hv), ↓reduceIte]
          exact finish_primitive (ctx := ctx) (pos := q.pos.val) (x := x) hs hb h h32
        simp only [ite_eq_right hv, ite_eq_left hv, ↓reduceIte]
        step as ⟨peek, hn⟩
        simp only [specGoal, Full.Read.scan] at hn
        rw [hm, show (specToken x).span.stop = x.span.stop.val by rfl, ← hn]
        cases peek with
        | Err e =>
          rw [WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        | Ok y =>
          simp only [specScan, kind_eq, show specTokenKind .Dot = .dot by rfl,
            show (specToken y).kind = specTokenKind y.kind by rfl,
            Std.bind_ok, decide_eq_true_eq]
          by_cases hy : specTokenKind y.kind = .dot
          · simp only [ite_eq_left hy, WP.spec_ok]
            exact ⟨.refl h, rfl, rfl⟩
          · simp only [ite_eq_right hy]
            exact finish_primitive (ctx := ctx) (pos := q.pos.val) (x := x) hs hb h h32

theorem parse_keyword_type_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_keyword_type src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .keyword_type ctx q.pos.val) ⦄ := by
  rw [parse_keyword_type]
  simpa only [reader.Input.run_plain] using
    read_keyword_type_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.type_word
