import Spec.TypeScript.Full.ReadLiteralType
import Spec.TypeScript.Full.ReadValidity
import Proofs.TypeScript.Parser.ParserLogical
import Proofs.TypeScript.Parser.FullTypeWrapper
import Spec.TypeScript.Full.LiteralTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.literal_type

open Spec.TypeScript

private theorem negative_error {s t out : full.Parser} {e : error.ParseError} {v : Full.Node}
    {stop : Nat} {tr : Initial.Derivation} {answer : Initial.Reply Full.Node}
    (post : full.FailurePost t out e (.hit v stop tr)) : full.FailurePost s out e answer := by
  cases e
  case TooLarge => exact post
  all_goals simp [full.FailurePost] at post

private theorem negative_hit_spec {src : Source} {s : full.Parser} {ctx : Initial.Context}
    {pos : Nat} {minus x : token.Token} {k : full.Kind} {label : String} {v : Full.Node}
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (bounds : minus.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length)
    (hd : full.decodeNode src (full.decode src s.nodes.val)
      ⟨x.span, full.project ctx, k⟩ = some v)
    (hs : v.span = specSpan x.span) :
    (do
      let (r, log) ← trace.Trace.push s.log minus
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let (r, t) ← primary.record { s with log } (full.project ctx) x k
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue p =>
          let (r, out) ← full.Parser.push t ⟨{ minus.span with stop := p.span.stop },
            full.project ctx, .PrefixUnaryExpression .Minus p.id⟩
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue u => literal_wrapper out (full.project ctx) u
          | .Break residual =>
            let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              full.Parsed (core.convert.FromSame error.ParseError) residual
            ok (e, out)
        | .Break residual =>
          let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            full.Parsed (core.convert.FromSame error.ParseError) residual
          ok (e, t)
      | .Break residual =>
        let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          full.Parsed (core.convert.FromSame error.ParseError) residual
        ok (e, { s with log })) ⦃ r out => full.NodePost src s r out
          (Full.negativeTypeHit ctx pos (specToken minus) (specToken x) label v) ⦄ := by
  step with trace.Trace.push_entries s.log minus h as ⟨r, l, hl⟩
  rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  have ext := full.Extends.append_log (s := s) hv ht
  apply WP.spec_bind (primary.record_spec (s := { s with log := l }) (x := x)
    (marks := []) hv h32 hd hs)
  rintro ⟨r, t⟩ ⟨he, post⟩
  have grow := ext.trans he
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨grow, negative_error post⟩
  | Ok p =>
    obtain ⟨_, _, _, hit, rel, tokens⟩ := post
    cases hit
    simp
    let span : Span := ⟨minus.span.start.val, x.span.stop.val⟩
    let unary := Full.Node.inContext ctx span .prefixUnaryExpression
      (.token .minus (by decide) (.child v .nil))
    let tr : Initial.Derivation :=
      ⟨[specToken minus, specToken x], [⟨.literal_type, label, pos, x.span.stop.val⟩]⟩
    have ub : minus.span.start.val ≤ p.span.stop.val ∧ p.span.stop.val ≤ src.length := by
      rw [← rel.1]
      exact bounds
    have means := rel.2.2
    unfold full.Means at means
    have decode : full.decodeNode src (full.decode src t.nodes.val)
        ⟨{ minus.span with stop := p.span.stop }, full.project ctx,
          .PrefixUnaryExpression .Minus p.id⟩ = some unary := by
      rw [full.decodeNode, ite_eq_left ub]
      simp only [means, unary, span, rel.1]
      rfl
    have hu : unary.span = specSpan { minus.span with stop := p.span.stop } := by
      change (⟨minus.span.start.val, x.span.stop.val⟩ : Span) = _
      rw [rel.1]
      rfl
    have htr : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed := by
      simpa [ht, tr] using tokens
    apply WP.spec_bind (full.push_node_spec (tr := tr) grow h32 decode hu htr)
    rintro ⟨r, out⟩ ⟨extendsState, post⟩
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨extendsState, negative_error post⟩
    | Ok u =>
      obtain ⟨_, _, _, hit, result, tokens⟩ := post
      cases hit
      simp
      have result' : full.NodeRel src out u unary x.span.stop.val := by
        rw [rel.1]
        exact result
      have finish : Full.negativeTypeHit ctx pos (specToken minus) (specToken x) label v =
          .hit (Full.Node.inContext ctx unary.span .literalType (.child unary .nil))
            x.span.stop.val tr := rfl
      rw [finish]
      exact literal_wrapper_spec (ctx := ctx) (tr := tr) result' extendsState h32 tokens

theorem negative_literal_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (ctx : Initial.Context)
    (pos : Nat) (minus : token.Token) (hm : ctx.mode = specMode s.mode)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hi : Initial.Doc.Reader.scan ⟨specMode s.mode, src.spec.entry⟩ src.spec.bytes pos .normal = .ok (specToken minus)) :
    negative_literal src s (full.project ctx) minus ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.negativeLiteralReply src.spec ctx pos (specToken minus)) ⦄ := by
  unfold negative_literal Full.Read.negativeLiteralReply
  step with read_number_ahead_spec src minus.span.stop s.mode as ⟨ahead, ha⟩
  simp only [Full.Read.probe] at ha
  rw [hm, show (specToken minus).span.stop = minus.span.stop.val by rfl, ← ha]
  cases ahead
  · simp
    exact ⟨.refl h, rfl, rfl⟩
  simp only [↓reduceIte]
  step as ⟨item, hx⟩
  simp only [specGoal, Full.Read.scan] at hx
  rw [← hx]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have hb := reader.scanned_bounds (x := x) hx.symm
    have bounds := (Full.Read.scan_valid (src := src.spec) (mode := specMode s.mode)
      (goal := .normal) (pos := minus.span.stop.val) (t := specToken x) hx.symm).1.1.bounds
    have lo := (reader.scanned_bounds (x := minus) hi).1
    have cover : minus.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ (specSource src.src).length :=
      ⟨Nat.le_trans lo bounds.1, bounds.2⟩
    simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
      show specTokenKind .NumericLiteral = .numericLiteral by rfl,
      show specTokenKind .BigIntLiteral = .bigIntLiteral by rfl,
      show specTokenKind x.kind = (specToken x).kind by rfl]
    by_cases hn : (specToken x).kind = .numericLiteral
    · simp only [ite_eq_left hn]
      refine negative_hit_spec (minus := minus) (x := x) (k := .NumericLiteral) h h32 cover ?_ rfl
      erw [full.decodeNode, ite_eq_left hb]; rfl
    simp only [ite_eq_right hn]
    by_cases hb' : (specToken x).kind = .bigIntLiteral
    · simp only [ite_eq_left hb']
      refine negative_hit_spec (minus := minus) (x := x) (k := .BigIntLiteral) h h32 cover ?_ rfl
      erw [full.decodeNode, ite_eq_left hb]; rfl
    · simp only [ite_eq_right hb', WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩

end seedbed_typescript.parser.literal_type
