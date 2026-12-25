import Proofs.TypeScript.Parser.DriverJsxBoxLeft
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_box

open Spec.TypeScript

open seedbed_typescript.parser.driver.jsx

def Form.afterLeft (src : Full.Read.Input) (ctx : Initial.Context) (call : Initial.Call Full.Value)
    (form : Form) (left : Token) (pos : Nat) : Initial.Reply Full.Node :=
  match form with
  | .Container => Full.jsxContainerRead src ctx call left.span.start pos
  | .Attribute => Full.jsxSpreadHead src ctx call false left.span.start pos
  | .Child => Full.jsxSpreadHead src ctx call true left.span.start pos

private theorem attribute_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (start : Usize) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (seen : Trace s t tr) (low : start.val ≤ q.pos.val) :
    (do let (r, u) ← marker src t q .Attribute
        match r with
        | .Ok pair =>
          let (m, pos) := pair
          let head : Head := ⟨s.log.live, start, { q with pos := pos }, m⟩
          ok (Step.Call (.Node .Expression)
            { q with pos := pos, context := { q.context with jsx_entry := .Expression } }
            (.Jsx (.Container head)), u)
        | .Err e => do let k ← failed e; ok (k, u))
      ⦃ next u => jsx.Goal src s q.depth.val (Initial.prependReply tr
        (Full.jsxSpreadHead src.spec ctx (Run src q.depth.val) false start.val q.pos.val))
        next u ⦄ := by
  simp only [marker, Std.bind_assoc, Full.jsxSpreadHead, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (import_token.take_spec src t q.pos .Ellipsis .Required ctx hm ext.2.1 trivial)
  rintro ⟨r, u⟩ ⟨more, result⟩
  have grow := ext.trans more
  simp only [import_token.Mode.read, show specTokenKind .Ellipsis = .ellipsis by rfl] at result
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, failed]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.import_required_noMiss result.2)
    case TooLarge => exact result
    all_goals rw [result]; rfl
  | Ok span =>
    obtain ⟨_, _, tail, hit, ⟨_, rfl, _, gt, _⟩, tokens⟩ := result
    simp [core.result.Result.Insts.CoreOpsTry.branch, hit, Full.import_bind_hit, Full.prependReply_append, hc]
    exact request_spec src s u ⟨s.log.live, start, { q with pos := span.stop, context := full.project ctx },
      .Attribute⟩ ctx (tr.append tail) (some none) (hm.trans (congrArg specMode more.1.symm))
      rfl h wide ih rfl grow (concat seen tokens) (low.trans gt) trivial

private theorem child_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (start : Usize) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (seen : Trace s t tr) (low : start.val ≤ q.pos.val)
    (dots : ∃ item, Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok item ∧
      item.kind = .ellipsis) :
    (do let (r, u) ← marker src t q .Child
        match r with
        | .Ok pair =>
          let (m, pos) := pair
          let head : Head := ⟨s.log.live, start, { q with pos := pos }, m⟩
          ok (Step.Call (.Node .Expression)
            { q with pos := pos, context := { q.context with jsx_entry := .Expression } }
            (.Jsx (.Container head)), u)
        | .Err e => do let k ← failed e; ok (k, u))
      ⦃ next u => jsx.Goal src s q.depth.val (Initial.prependReply tr
        (Full.jsxSpreadHead src.spec ctx (Run src q.depth.val) true start.val q.pos.val))
        next u ⦄ := by
  obtain ⟨token, scan, kind⟩ := dots
  obtain ⟨r, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src q.pos .Normal t.mode)
  simp only [specGoal, ← hm] at hs
  have result := hs.trans scan
  cases r with
  | Err => contradiction
  | Ok x =>
    change ScanResult.ok (specToken x) = .ok token at result
    cases result
    have dots : specTokenKind x.kind = .ellipsis := kind
    have advance := (reader.scan_valid scan).1.1.bounds
    have bounds := reader.scanned_bounds (x := x) scan
    let value := Full.Node.inContext ctx (specSpan x.span) .dotDotDotToken .nil
    have dec : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
        ⟨x.span, q.context, .DotDotDotToken⟩ = some value := by
      rw [full.decodeNode, ite_eq_left bounds, hc]
      rfl
    simp only [marker, eq, Std.bind_ok, Std.bind_assoc, kind_eq, dots, decide_eq_true_eq, show specTokenKind .Ellipsis = .ellipsis by rfl,
      ↓reduceIte, Full.jsxSpreadHead, Full.importToken, scan, kind, Full.import_bind_hit,
      Full.prependReply_append]
    apply WP.spec_bind (primary.record_spec (x := x) (marks := []) ext.2.1 wide dec rfl)
    rintro ⟨r, u⟩ ⟨more, post⟩
    have grow := ext.trans more
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, failed]
      cases e
      case Miss => exact False.elim (by cases post.2)
      case TooLarge => exact Delivers.done ⟨grow, post⟩
      all_goals contradiction
    | Ok p =>
      obtain ⟨_, _, _, hit, ⟨cursor, _, means⟩, tokens⟩ := post
      cases hit
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        show (specToken x).span.stop = x.span.stop.val by rfl, cursor, hc, child_marker]
      exact request_spec src s u ⟨s.log.live, start,
        { q with pos := p.span.stop, context := full.project ctx }, .Child p.id⟩ ctx _ (some (some value))
        (hm.trans (congrArg specMode more.1.symm)) rfl h wide ih rfl grow
        (concat seen (last := ⟨[specToken x], []⟩) tokens)
        (low.trans (advance.1.trans cursor.le)) means

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (form : Form)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q form ⦃ k u => jsx.Goal src s q.depth.val
      (Initial.bindReply (form.read src.spec ctx q.pos.val)
        (Form.afterLeft src.spec ctx (Run src q.depth.val) form)) k u ⦄ := by
  simp only [start, trace.Trace.checkpoint, Std.bind_ok]
  apply WP.spec_bind (left_spec src s q form ctx hm hc h)
  rintro ⟨r, t⟩ ⟨ext, result⟩
  cases r with
  | Err e =>
    simp [failed]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => exact ⟨result.1, by rw [result.2]; rfl⟩
    case TooLarge => exact result
    all_goals rw [result]; rfl
  | Ok span =>
    obtain ⟨left, _, first, hit, ⟨spanEq, rfl, lo, _⟩, seen⟩ := result
    have mode := hm.trans (congrArg specMode ext.1.symm)
    let inner := { q with pos := span.stop }
    rw [hit, Full.import_bind_hit]
    cases form with
    | Attribute =>
      rw [Form.afterLeft, spanEq]
      exact attribute_spec src s t inner ctx span.start first mode hc h wide ih ext seen lo
    | Child =>
      rw [Form.afterLeft, spanEq]
      exact child_spec src s t inner ctx span.start first mode hc h wide ih ext seen lo
        (Form.read_child hit)
    | Container =>
      simp only [Form.afterLeft, marker, Std.bind_ok, hc, spanEq]
      erw [WP.spec_ok]
      exact request_spec src s t ⟨s.log.live, span.start, { inner with context := full.project ctx },
        .None⟩ ctx first none mode rfl h wide ih rfl ext seen lo trivial

end seedbed_typescript.parser.driver.jsx_box
