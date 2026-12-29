import Proofs.TypeScript.Parser.FullLiteral
import Proofs.TypeScript.Parser.FullNegativeType
import Proofs.TypeScript.Parser.FullTypeWord
import Proofs.TypeScript.Parser.FullTypeWrapper
import Spec.TypeScript.Full.LiteralTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.literal_type

open Spec.TypeScript

theorem invalid_keyword_eq (ctx : Initial.Context) (x : token.Token) :
    invalid_keyword (full.project ctx) x.kind x.flags =
      ok (Full.invalidLiteralKeyword ctx (specToken x)) := by
  unfold Full.invalidLiteralKeyword
  rw [show (specToken x).kind = specTokenKind x.kind by rfl]
  generalize x.kind = k
  cases k <;> simp only [invalid_keyword, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    first | rfl | exact type_word.invalid_escape_eq ctx x

theorem unsigned_literal_spec {src : Source} {s : full.Parser} {ctx : Initial.Context}
    {x : token.Token} {k : full.Kind} {v : Full.Node} {pos : Nat} {label : String}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hd : full.decodeNode src (full.decode src s.nodes.val)
      ⟨x.span, full.project ctx, k⟩ = some v)
    (hs : v.span = specSpan x.span) :
    unsigned_literal s (full.project ctx) x k ⦃ r out => full.NodePost src s r out
      (Full.literalTypeHit ctx pos (specToken x) label v) ⦄ := by
  unfold unsigned_literal
  apply WP.spec_bind (primary.record_spec (x := x)
    (marks := [⟨.literal_type, label, pos, x.span.stop.val⟩]) h h32 hd hs)
  rintro ⟨r, t⟩ ⟨grow, post⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨grow, ?_⟩
    cases e
    case TooLarge => exact post
    all_goals simp [full.FailurePost] at post
  | Ok p =>
    obtain ⟨_, _, _, hit, rel, tokens⟩ := post
    cases hit
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    have publish := literal_wrapper_spec (ctx := ctx)
      (tr := ⟨[specToken x], [⟨.literal_type, label, pos, x.span.stop.val⟩]⟩)
      rel grow h32 tokens
    rw [hs] at publish
    exact publish

theorem read_literal_type_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_literal_type src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .literal_type ctx q.pos.val) ⦄ := by
  unfold read_literal_type
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_literal_type, Full.Read.literalTypeReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
        show specTokenKind .Minus = .minus by rfl,
        show specTokenKind .NoSubstitutionTemplateLiteral = .noSubstitutionTemplateLiteral by rfl,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      by_cases hn : (specToken x).kind = .minus
      · simp only [ite_eq_left hn]
        exact negative_literal_spec src s ctx q.pos.val x hm h h32 hi.symm
      simp only [ite_eq_right hn, Full.unsignedLiteralReply]
      have hb := reader.scanned_bounds (x := x) hi.symm
      by_cases ht : (specToken x).kind = .noSubstitutionTemplateLiteral
      · simp only [ite_eq_left ht]
        refine unsigned_literal_spec (x := x) h h32 ?_ rfl
        erw [full.decodeNode, ite_eq_left hb]; rfl
      simp only [ite_eq_right ht]
      have lookup := primary.ordinary_literal_spec x ctx _ (full.decode (specSource src.src) s.nodes.val) hb
      cases hl : Full.ordinaryLiterals.find? (fun leaf => (specToken x).kind == leaf.token) with
      | none =>
        rw [hl] at lookup
        change primary.ordinary_literal x.kind x.flags.braced = ok none at lookup
        simp only [lookup, Std.bind_ok, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      | some leaf =>
        rw [hl] at lookup
        obtain ⟨k, hk, hd⟩ := lookup
        simp only [hk, Std.bind_ok, invalid_keyword_eq]
        by_cases he : Full.invalidLiteralKeyword ctx (specToken x) = true
        · simp only [ite_eq_left he, WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        · simp only [ite_eq_right he]
          exact unsigned_literal_spec (x := x) h h32 hd rfl

theorem parse_literal_type_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_literal_type src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .literal_type ctx q.pos.val) ⦄ := by
  rw [parse_literal_type]
  simpa only [reader.Input.run_plain] using
    read_literal_type_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.literal_type
