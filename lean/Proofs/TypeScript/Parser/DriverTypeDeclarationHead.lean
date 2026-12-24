import Proofs.TypeScript.Parser.DriverArrowKind
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.NamespaceLead
import Spec.TypeScript.RunHitLe
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_declaration

open Spec.TypeScript

structure Lead.Valid (src : Source) (s : full.Parser) (q : full.Request) (t : full.Parser)
    (lead : Lead) (v : Token × Full.Node) (stop : Nat) : Prop where
  request : lead.q = q
  saved : lead.saved = s.log.live
  first : v.1.span.start = lead.start.val
  ident : full.Means src t lead.ident v.2
  cursor : stop = lead.pos.val
  lo : lead.start.val ≤ lead.pos.val
  hi : lead.pos.val ≤ src.length

theorem Lead.Valid.grow {src : Source} {s t u : full.Parser} {q : full.Request}
    {lead : Lead} {v : Token × Full.Node} {stop : Nat}
    (valid : lead.Valid src s q t v stop) (more : full.Extends t u) :
    lead.Valid src s q u v stop :=
  ⟨valid.request, valid.saved, valid.first, valid.ident.grow more.2.2.1, valid.cursor, valid.lo, valid.hi⟩

private theorem issue_spec (ctx : Initial.Context) (keyword : token.TokenKind) (x : token.Token) :
    issue (full.project ctx) keyword x ⦃ r =>
      Full.typeNameCheck ctx (specTokenKind keyword) (specToken x) = r.map (·.val) ⦄ := by
  have role : arrow_probe.«name» (full.project ctx) x.kind =
      ok (Full.typeParameterName ctx (specToken x)) := arrow_probe.name_eq ctx x.kind
  simp only [issue, kind_eq, yield_expression.preceding_line_break_eq, role, Std.bind_ok,
    Full.typeNameCheck,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .Eof = .eof by rfl, show specTokenKind .KwType = .kwType by rfl]
  by_cases kw : specTokenKind keyword = .kwType <;>
    by_cases eof : specTokenKind x.kind = .eof <;>
    cases (specToken x).precedingLineBreak <;> cases Full.typeParameterName ctx (specToken x) <;>
    simp [kw, eof, WP.spec_ok] <;> rfl

private theorem quote_test {α : Type} (p q : Prop) [Decidable p] [Decidable q] (a b : α) :
    (if p then if q then a else b else b) = if p ∧ q then a else b := by
  by_cases hp : p <;> simp [hp]

theorem head_any_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (keyword : token.TokenKind)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    head src s q keyword ⦃ r t => full.Post (Lead.Valid (specSource src) s q) s r t
      (Full.namespaceLead (specSource src) ctx q.pos.val q.depth.val
        (specTokenKind keyword)) ⦄ := by
  rw [head, Full.namespaceLead, Full.importWord]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro first hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases first with
  | Err =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := primary.scanned_bounds (x := x) hs.symm
    simp only [kind_ne, Std.bind_ok, specScan, hc, type_word.invalid_escape_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases key : specTokenKind x.kind = specTokenKind keyword
    case neg =>
      simp only [ite_eq_right key, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left key, Bool.false_eq_true, ↓reduceIte]
    by_cases bad : (!ctx.flags.typeProbe &&
        ((specToken x).flags.fixed || (specToken x).flags.braced)) = true
    · simp only [ite_eq_left bad, WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    simp only [ite_eq_right bad, Full.import_bind_hit, Full.namespaceLook]
    apply WP.spec_bind (scanner.scan_correct src x.span.stop .Normal s.mode)
    intro look hn
    simp only [specGoal, ← hm] at hn
    erw [← hn]
    cases look with
    | Err =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok y =>
      simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq, quote_test,
        show (specToken y).kind = specTokenKind y.kind by rfl,
        show specTokenKind .KwModule = .kwModule by rfl,
        show specTokenKind .StringLiteral = .stringLiteral by rfl]
      by_cases quoted : specTokenKind keyword = .kwModule ∧ specTokenKind y.kind = .stringLiteral
      · simp only [ite_eq_left quoted, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_right quoted]
      apply WP.spec_bind (issue_spec ctx keyword y)
      intro offset check
      simp only [check]
      cases offset with
      | some atByte =>
        rw [WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      | none =>
        simp only [trace.Trace.checkpoint, Std.bind_ok, Option.map_none, Initial.bindReply_pure]
        step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, hp⟩
        rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
        let t := {s with log}
        have ext : full.Extends s t := full.Extends.append_log hv ht
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        apply WP.spec_bind (primary.parse_identifier_reference_spec src t
          {q with pos := x.span.stop, context := full.project ctx} ctx hm rfl hv h32)
        rintro ⟨r, out⟩ ⟨more, post⟩
        have grow := ext.trans more
        cases r with
        | Err e =>
          cases e <;> erw [WP.spec_ok] <;> refine ⟨grow, ?_⟩
          case Miss => erw [post.2]; rfl
          case TooLarge => exact post
          all_goals erw [post]; rfl
        | Ok ident =>
          obtain ⟨v, _, tr, hit, ⟨rfl, sp, resolved⟩, seen⟩ := post
          have le := bounds.1.trans (Initial.run_hit_le hit)
          have limits := resolved.bounds
          rw [sp] at limits
          erw [WP.spec_ok, hit]
          refine ⟨grow, _, _, _, rfl, ⟨rfl, rfl, rfl, resolved, rfl, le, limits.2⟩, ?_⟩
          simp [seen, t, ht, Initial.Derivation.append]

theorem head_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (keyword : token.TokenKind)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ne : specTokenKind keyword ≠ .kwModule) :
    head src s q keyword ⦃ r t => full.Post (Lead.Valid (specSource src) s q) s r t
      (Full.typeDeclarationLead (specSource src) ctx q.pos.val q.depth.val
        (specTokenKind keyword)) ⦄ := by
  rw [← Full.namespaceLead_ordinary ne]
  exact head_any_spec src s q keyword ctx hm hc h h32

end seedbed_typescript.parser.driver.type_declaration
