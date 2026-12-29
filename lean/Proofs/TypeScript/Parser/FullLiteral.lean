import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadPrimaries
import Proofs.TypeScript.Parser.FullLeaves
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.primary

open Spec.TypeScript

theorem ordinary_literal_spec (x : token.Token) (ctx : Initial.Context) (src : Source)
    (t : full.Table) (hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length) :
    match Full.ordinaryLiterals.find? (fun leaf => (specToken x).kind == leaf.token) with
    | none => ordinary_literal x.kind x.flags.braced = ok none
    | some leaf => ∃ k, ordinary_literal x.kind x.flags.braced = ok (some k) ∧
        full.decodeNode src t ⟨x.span, full.project ctx, k⟩ =
          some (.inContext ctx (specSpan x.span) leaf.kind (leaf.fields (specToken x))) := by
  have hx : (specToken x).kind = specTokenKind x.kind := rfl
  simp only [ordinary_literal, kind_eq, Std.bind_ok, decide_eq_true_eq, hx,
    show specTokenKind .KwNull = .kwNull by rfl, show specTokenKind .KwTrue = .kwTrue by rfl,
    show specTokenKind .KwFalse = .kwFalse by rfl,
    show specTokenKind .NumericLiteral = .numericLiteral by rfl,
    show specTokenKind .BigIntLiteral = .bigIntLiteral by rfl,
    show specTokenKind .StringLiteral = .stringLiteral by rfl]
  generalize specTokenKind x.kind = k
  by_cases hn : k = .kwNull
  · subst k
    exact ⟨.NullKeyword, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  by_cases ht : k = .kwTrue
  · subst k
    exact ⟨.TrueKeyword, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  by_cases hf : k = .kwFalse
  · subst k
    exact ⟨.FalseKeyword, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  by_cases hd : k = .numericLiteral
  · subst k
    exact ⟨.NumericLiteral, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  by_cases hb' : k = .bigIntLiteral
  · subst k
    exact ⟨.BigIntLiteral, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  by_cases hs : k = .stringLiteral
  · subst k
    exact ⟨.StringLiteral x.flags.braced, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  simp [Full.ordinaryLiterals, Full.numericLeaf, Full.bigintLeaf, Full.stringLeaf,
    hn, ht, hf, hd, hb', hs]

private theorem either_slash {α : Type} (p q : Prop) [Decidable p] [Decidable q] (a b : α) :
    (if p then a else if q then a else b) = if p ∨ q then a else b := by
  by_cases hp : p <;> simp [hp]

theorem read_literal_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_literal src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .literal ctx q.pos.val) ⦄ := by
  unfold read_literal
  split
  next he =>
    have zero : q.depth.val = 0 := by scalar_tac
    rw [zero, WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  next he =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_literal, Full.Read.literalReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := reader.scanned_bounds (src := specSource src.src) (x := x) hi.symm
      have lookup := ordinary_literal_spec x ctx _ (full.decode (specSource src.src) s.nodes.val) hb
      cases hl : Full.ordinaryLiterals.find? (fun leaf => (specToken x).kind == leaf.token) with
      | some leaf =>
        rw [hl] at lookup
        obtain ⟨k, hk, hd⟩ := lookup
        simp only [specScan, hl, hk, Std.bind_ok, Full.Leaf.hit]
        exact record_spec (v := .inContext ctx (specSpan x.span) leaf.kind
          (leaf.fields (specToken x))) h h32 hd rfl
      | none =>
        rw [hl] at lookup
        change ordinary_literal x.kind x.flags.braced = ok none at lookup
        simp only [specScan, hl, lookup, Std.bind_ok]
        have hx : specTokenKind x.kind = (specToken x).kind := rfl
        simp only [kind_eq x.kind, Std.bind_ok, hx, decide_eq_true_eq,
          show specTokenKind .Slash = .slash by rfl,
          show specTokenKind .SlashAssign = .slashAssign by rfl]
        rw [either_slash]
        by_cases hs : (specToken x).kind = .slash ∨ (specToken x).kind = .slashAssign
        · simp only [ite_eq_left hs]
          step as ⟨item, hi⟩
          simp only [specGoal, Full.Read.scan] at hi
          rw [← hi]
          cases item with
          | Err e =>
            rw [WP.spec_ok]
            exact ⟨.refl h, rfl⟩
          | Ok y =>
            have hy : specTokenKind y.kind = (specToken y).kind := rfl
            have ht : specTokenKind .Regex = Full.regexLeaf.token := rfl
            simp only [kind_eq, Std.bind_ok, ht, hy, decide_eq_true_eq, specScan, Full.Leaf.read]
            by_cases hit : (specToken y).kind = Full.regexLeaf.token
            · simp only [ite_eq_left hit, Full.Leaf.hit]
              refine record_spec (v := .inContext ctx (specSpan y.span)
                .regularExpressionLiteral (.derived .nil)) h h32 ?_ rfl
              rw [full.decodeNode, ite_eq_left (reader.scanned_bounds (src := specSource src.src) (x := y) hi.symm)]
              rfl
            · simp only [ite_eq_right hit, WP.spec_ok]
              exact ⟨.refl h, rfl, rfl⟩
        · simp only [ite_eq_right hs, WP.spec_ok]
          exact ⟨.refl h, rfl, rfl⟩

theorem parse_literal_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_literal src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .literal ctx q.pos.val) ⦄ := by
  rw [parse_literal]
  simpa only [reader.Input.run_plain] using
    read_literal_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.primary
