import Proofs.TypeScript.Parser.FullNamespaceName
import Proofs.TypeScript.Parser.FullNamespacePush
import Proofs.TypeScript.Parser.FullTypeWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.namespace_word

open Spec.TypeScript

private theorem namespace_error {s t out : full.Parser} {e : error.ParseError}
    {ctx : Initial.Context} {pos : Nat} {exporting : Bool} {star kw : Token}
    {answer : Initial.Reply Full.Node} (noMiss : answer ≠ .fail .miss)
    (post : full.FailurePost t out e answer) :
    full.FailurePost s out e (Full.namespaceWordFinish ctx pos exporting star kw answer) := by
  cases e
  case Miss => exact False.elim (noMiss post.2)
  case TooLarge => exact post
  all_goals rw [post]; rfl

private theorem namespace_progress {src : Source} {ctx : Initial.Context} {pos d stop : Nat}
    {exporting : Bool} {v : Full.Node} {tr : Initial.Derivation} (le : pos ≤ src.length)
    (hit : Full.namespaceNameReply src ctx pos exporting
      (if exporting then Initial.run Full.grammar src d .module_export_name ctx pos
       else Initial.run Full.grammar src d .identifier_reference ctx pos) = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  have child := Full.namespaceName_hit hit
  cases exporting
  · exact Initial.Ranks.run_progress Full.grammar_checked (r := .identifier_reference)
      (by rfl) le child
  · exact Initial.Ranks.run_progress Full.grammar_checked (r := .module_export_name)
      (by rfl) le child

private theorem kind_ne (a b : token.TokenKind) :
    core.cmp.PartialEq.ne.trait_default token.TokenKind.Insts.CoreCmpPartialEqTokenKind a b =
      ok (if specTokenKind a = specTokenKind b then false else true) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, kind_eq]
  by_cases hk : specTokenKind a = specTokenKind b <;> simp [hk]

theorem namespace_word_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (exporting : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    namespace_word src s q exporting ⦃ r out => full.NodePost (specSource src) s r out
      (if exporting then Initial.run Full.grammar (specSource src) q.depth.val .namespace_export ctx q.pos.val
       else Initial.run Full.grammar (specSource src) q.depth.val .namespace_import ctx q.pos.val) ⦄ := by
  unfold namespace_word
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    cases exporting <;> exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    have answer : (if exporting then Full.namespaceWordReply (specSource src) ctx q.pos.val d true
        else Full.namespaceWordReply (specSource src) ctx q.pos.val d false) =
        Full.namespaceWordReply (specSource src) ctx q.pos.val d exporting := by cases exporting <;> rfl
    rw [hd, Full.run_namespace_export, Full.run_namespace_import, answer, Full.namespaceWordReply, hm]
    step as ⟨first, hs⟩
    simp only [specGoal] at hs
    rw [← hs]
    cases first with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok star =>
      have lo := (primary.scanned_bounds (x := star) hs.symm).1
      simp only [kind_ne, Std.bind_ok, specScan,
        show specTokenKind .Star = .star by rfl,
        show (specToken star).kind = specTokenKind star.kind by rfl]
      by_cases hk : specTokenKind star.kind = .star
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      step as ⟨second, ht⟩
      simp only [specGoal] at ht
      rw [show (specToken star).span.stop = star.span.stop.val by rfl, ← ht]
      cases second with
      | Err e =>
        rw [WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      | Ok kw =>
        have bounds := (Initial.scan_valid (t := specToken kw) ht.symm).1.1.bounds
        simp only [specScan, show specTokenKind .KwAs = .kwAs by rfl,
          show (specToken kw).kind = specTokenKind kw.kind by rfl]
        by_cases ha : specTokenKind kw.kind = .kwAs
        case neg =>
          cases exporting
          · simp [ha]
            exact ⟨.refl h, rfl⟩
          · simp [ha]
            exact ⟨.refl h, rfl, rfl⟩
        simp only [ite_eq_left ha, Bool.false_eq_true, ↓reduceIte, hc,
          type_word.invalid_escape_eq, Std.bind_ok]
        by_cases he : (!ctx.flags.typeProbe &&
          ((specToken kw).flags.fixed || (specToken kw).flags.braced)) = true
        · simp only [ite_eq_left he, WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        simp only [ite_eq_right he]
        step as ⟨i, hi⟩
        have eq : d = i.val := by scalar_tac
        rw [eq]
        step with trace.Trace.trace_push_spec s.log star h as ⟨r, l, hl⟩
        rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, firstLog⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have ext := full.Extends.append_log (s := s) hv firstLog
        step with trace.Trace.trace_push_spec l kw hv as ⟨r, l', hl'⟩
        rcases hl' with ⟨rfl, heq, hmax⟩ | ⟨rfl, hv', _, secondLog⟩
        · subst l'
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨ext, Or.inr (hmax ▸ (show l.live.val ≤ l.slots.val.length from hv))⟩
        simp only [Std.bind_ok]
        have ext' := ext.trans (full.Extends.append_log (s := { s with log := l }) hv' secondLog)
        apply WP.spec_bind (namespace_name_spec src { s with log := l' }
          { q with pos := kw.span.stop, depth := i } exporting ctx hm hc hv' h32)
        rintro ⟨r, t⟩ ⟨extendsState, post⟩
        have grow := ext'.trans extendsState
        cases r with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨grow, namespace_error (Full.namespaceName_committed _ _) post⟩
        | Ok p =>
          obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
          change Full.namespaceNameReply (specSource src) ctx kw.span.stop.val exporting
            (if exporting then Initial.run Full.grammar (specSource src) i.val .module_export_name
              ctx kw.span.stop.val else Initial.run Full.grammar (specSource src) i.val
                .identifier_reference ctx kw.span.stop.val) = .hit v stop tr at hit
          have progress := namespace_progress bounds.2 hit
          have span := Nat.le_trans lo (Nat.le_trans bounds.1 progress.1.le)
          have traceEq : t.log.tokens.map specToken = s.log.tokens.map specToken ++
              specToken star :: specToken kw :: tr.tokens := by
            simpa [secondLog, firstLog] using tokens
          have publish := namespace_publish (ctx := ctx) (tr := tr) (star := star) (kw := kw)
            rel ⟨span, progress.2⟩ grow h32 q.pos.val exporting traceEq
          simp [show (specToken kw).span.stop = kw.span.stop.val by rfl]
          rw [hit]
          cases exporting <;> exact publish

theorem parse_namespace_import_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_namespace_import src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .namespace_import ctx q.pos.val) ⦄ :=
  namespace_word_spec src s q false ctx hm hc h h32

theorem parse_namespace_export_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_namespace_export src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .namespace_export ctx q.pos.val) ⦄ :=
  namespace_word_spec src s q true ctx hm hc h h32

end seedbed_typescript.parser.namespace_word
