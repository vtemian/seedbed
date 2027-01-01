import Proofs.TypeScript.Parser.FullJsxTag
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_member

open Spec.TypeScript

theorem finish_closing_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (left : token.Token) (p : full.Parsed)
    {tagNode : Full.Node} {stop : Nat} {inner : Initial.Derivation}
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (ext : full.Extends s t) (h32 : U32.max < Usize.max)
    (rel : full.NodeRel (specSource src.src) t p tagNode stop) (lo : left.span.start.val ≤ stop)
    (tokens : trace.view t.log.entries =
      trace.view s.log.entries ++ Full.HintReport.atom (specToken left) ++ inner.observed) :
    finish_closing src t q left.span.start p ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.jsxClosingFinish src.spec ctx q.pos.val (specToken left) (.hit tagNode stop inner)) ⦄ := by
  obtain ⟨rfl, _, child⟩ := rel
  unfold finish_closing
  rw [Full.Read.jsxClosingFinish, hm]
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨ext, rfl⟩
  | Ok right =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken right).kind = specTokenKind right.kind by rfl,
      show specTokenKind .Greater = .greater by rfl]
    by_cases hr : specTokenKind right.kind = .greater
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte, WP.spec_ok]
      exact ⟨ext, rfl⟩
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.push_entries t.log right ext.2.1 as ⟨r, l, hl⟩
    rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
    have grow := ext.trans (full.Extends.append_log (s := t) hv ht)
    have bounds := (Full.Read.scan_valid (src := src.spec) (t := specToken right) hi.symm).1.1.bounds
    have span : left.span.start.val ≤ right.span.stop.val ∧
        right.span.stop.val ≤ (specSource src.src).length := ⟨Nat.le_trans lo bounds.1, bounds.2⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Full.jsxClosingHit, hc]
    refine full.push_node_spec grow h32 ?_ rfl ?_
    · unfold full.Means at child
      erw [full.decodeNode, ite_eq_left span]
      simp only [child]
      rfl
    · have flushed := Initial.Derivation.observed_append inner ⟨[specToken right], []⟩
      simp [Initial.Derivation.append] at flushed
      simp [ht, tokens, flushed]

theorem read_jsx_closing_element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_jsx_closing_element src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .jsx_closing_element ctx q.pos.val) ⦄ := by
  unfold read_jsx_closing_element
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_jsx_closing_element, Full.Read.jsxClosingElementReply, hm]
    obtain ⟨mode, log, nodes⟩ := s
    cases mode
    · simp [specMode]
      exact ⟨.refl h, rfl, rfl⟩
    let s : full.Parser := ⟨.Tsx, log, nodes⟩
    simp [specMode, -Initial.Doc.scan_child]
    step as ⟨item, hi⟩
    simp only [specGoal, specMode, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok left =>
      have lo := (reader.scanned_bounds (src := specSource src.src) (x := left) hi.symm).1
      have bound := (Full.Read.scan_valid (src := src.spec) (t := specToken left) hi.symm).1.1.bounds.2
      simp only [specScan, kind_ne, Std.bind_ok,
        show (specToken left).kind = specTokenKind left.kind by rfl,
        show specTokenKind .LessSlash = .lessSlash by rfl]
      by_cases hl : specTokenKind left.kind = .lessSlash
      case neg =>
        simp only [ite_eq_right hl, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte,
        show (specToken left).span.stop = left.span.stop.val by rfl]
      step as ⟨i, hi⟩
      have eq : d = i.val := by scalar_tac
      rw [eq]
      step with trace.Trace.push_entries s.log left h as ⟨r, l, ht⟩
      rcases ht with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, first⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with read_jsx_tag_name_spec src { s with log := l }
        { q with pos := left.span.stop, depth := i } ctx hm hc hv h32 as ⟨r, t, hp⟩
      obtain ⟨he, post⟩ := hp
      have ext := (full.Extends.append_log (s := s) hv first).trans he
      cases r with
      | Err e =>
        cases e <;> simp [error.cut,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;> refine ⟨ext, ?_⟩
        case Miss => rw [post.2]; rfl
        case TooLarge => exact post
        all_goals rw [post]; rfl
      | Ok p =>
        obtain ⟨tagNode, stop, inner, hit, rel, tokens⟩ := post
        change Full.Read.run Full.grammar src.spec i.val .jsx_tag_name ctx left.span.stop.val =
          .hit tagNode stop inner at hit
        have progress := Full.Read.run_progress Full.grammar_checked
          (r := .jsx_tag_name) (by rfl) bound hit
        have modeEq : ctx.mode = specMode t.mode := hm.trans (congrArg specMode ext.1.symm)
        simp [error.cut, hit, Initial.cutReply]
        refine finish_closing_spec src s t q ctx left p modeEq hc ext h32 rel
          (Nat.le_trans lo progress.1.le) ?_
        simpa [first] using tokens

theorem parse_jsx_closing_element_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_jsx_closing_element src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .jsx_closing_element ctx q.pos.val) ⦄ := by
  rw [parse_jsx_closing_element]
  simpa only [reader.Input.run_plain] using
    read_jsx_closing_element_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.jsx_member
