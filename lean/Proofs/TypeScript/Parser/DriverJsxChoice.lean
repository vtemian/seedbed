import Proofs.TypeScript.Parser.DriverJsxCommon
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_choice

open Spec.TypeScript

open seedbed_typescript.parser.driver.jsx

variable {src : reader.Input} {s : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {a b : Initial.Reply Full.Node} {k : rule.NodeRule} {alt : Next}

private theorem choose [src.Fresh] (owner : Rule) (label : String)
    (link : Linked src.spec s q.context ctx)
    (start : Launch src s { q with context := full.project ctx } (.Node k) (nodePost src s a))
    (rest : ∀ t, full.Extends s t → after q alt (.Err (.Parse .Miss)) ⦃ next =>
      jsx.Goal src t q.depth.val b next t ⦄)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    request q k alt ⦃ next => jsx.Goal src s q.depth.val
      (Initial.choiceReply (Initial.markReply owner label q.pos.val a) b) next s ⦄ := by
  simp only [request, link.strip_eq, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _) start
  intro r t answer
  have eq : resume src t (.Jsx (.Next q alt)) r =
      (do let k ← after q alt r; ok (k, t)) := rfl
  rw [eq]
  by_cases miss : r = .Err (.Parse .Miss)
  · subst r
    obtain ⟨ext, tokens, rfl⟩ := answer
    apply WP.spec_bind (rest t ext)
    intro k result
    rw [WP.spec_ok]
    exact result.mono fun _ _ ht => dispatch.StagePost.retry ext tokens ht
  · have same : after q alt r = ok (.Done r) := by
      cases r with
      | Ok => simp [after]
      | Err e =>
        cases e with
        | Pending => simp [after]
        | Parse p => cases p <;> first | contradiction | simp [after]
    rw [same, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ((dispatch.StagePost.tagged answer owner label _ quiet).keep miss b)

theorem continue_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (owner : Rule) (hm : ctx.mode = specMode s.mode)
    (link : Linked src.spec s q.context ctx) (h : s.log.Valid) (ih : Children src q.depth.val)
    (quiet : owner ≠ .left_hand_side ∧ owner ≠ .import_type := by decide) :
    request q .JsxExpression .Fragment ⦃ next => jsx.Goal src s q.depth.val
      (Full.jsxContinue ctx (Run src q.depth.val) owner q.pos.val) next s ⦄ := by
  rw [Full.jsxContinue]
  let child := { q with context := full.project ctx }
  apply choose owner "expression" (alt := .Fragment) (quiet := quiet) link
    (ih s child (.Node .JsxExpression) ctx rfl hm rfl h)
  intro t ext
  have mode := hm.trans (congrArg specMode ext.1.symm)
  simp [after]
  apply choose owner "fragment" (alt := .Element) (quiet := quiet) (link.grow ext)
    (ih t child (.Node .JsxFragment) ctx rfl mode rfl ext.2.1)
  intro u more
  simp [after]
  exact Delivers.forward (ih u q (.Node .JsxElement) ctx rfl
    (mode.trans (congrArg specMode more.1.symm)) ((link.grow ext).grow more) more.2.1) quiet

private theorem child_tail (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (link : Linked src.spec s q.context ctx) (h : s.log.Valid) (ih : Children src q.depth.val) :
    (do let step ← request q .JsxSpreadChild .Expression; ok (step, s))
      ⦃ next t => jsx.Goal src s q.depth.val
        (Initial.choiceReply (Initial.markReply .jsx_child "spread" q.pos.val
          (Run src q.depth.val .jsx_spread_child ctx q.pos.val))
          (Full.jsxContinue ctx (Run src q.depth.val) .jsx_child q.pos.val)) next t ⦄ := by
  let child := { q with context := full.project ctx }
  apply WP.spec_bind (choose .jsx_child "spread" (alt := .Expression) link (b := Full.jsxContinue ctx
    (Run src q.depth.val) .jsx_child q.pos.val)
    (ih s child (.Node .JsxSpreadChild) ctx rfl hm rfl h) ?_)
  · intro step good; rw [WP.spec_ok]; exact good
  · intro t ext
    simp [after]
    exact continue_spec src t q ctx _ (hm.trans (congrArg specMode ext.1.symm))
      (link.grow ext) ext.2.1 ih

private theorem leaf_spec [src.Fresh] (link : Linked src.spec s q.context ctx) (x : token.Token)
    (kind : full.Kind) (v : Full.Node) (marks : List Initial.Mark) (h : s.log.Valid)
    (h32 : U32.max < Usize.max)
    (decoded : full.decodeNode src.spec (full.decode src.spec s.nodes.val)
      ⟨x.span, full.project ctx, kind⟩ = some v)
    (quiet : Initial.Derivation.observed ⟨[specToken x], marks⟩ =
      Full.HintReport.atom (specToken x) := by rfl) :
    leaf s q x kind ⦃ next t => jsx.Goal src s q.depth.val
      (.hit v x.span.stop.val ⟨[specToken x], marks⟩) next t ⦄ := by
  simp only [leaf, link.strip_eq, Std.bind_ok]
  apply WP.spec_bind (primary.record_spec (x := x) (marks := marks) h h32 decoded
    (full.decodeNode_span decoded) quiet)
  rintro ⟨r, t⟩ ⟨ext, result⟩
  cases r with
  | Err err =>
    simp [failed]
    exact Delivers.done ⟨ext, result⟩
  | Ok p =>
    obtain ⟨_, _, _, hit, rel, tokens⟩ := result
    cases hit
    erw [WP.spec_ok]
    exact Delivers.done ⟨ext, v, _, _, rfl, ⟨p, rfl, rel⟩, tokens⟩

theorem value_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (link : Linked src.spec s q.context ctx) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    value src s q ⦃ next t => jsx.Goal src s q.depth.val (Full.jsxValueRead src.spec ctx
      (Run src q.depth.val) q.pos.val) next t ⦄ := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src q.pos .JsxAttribute s.mode)
  simp only [specGoal, ← hm] at hs
  simp only [value, Full.jsxValueRead, eq, Std.bind_ok, ← hs]
  cases item with
  | Err =>
    simp [failed]
    exact Delivers.done ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := reader.scanned_bounds (x := x) hs.symm
    simp only [specScan, kind_eq, Std.bind_ok, show specTokenKind .StringLiteral = .stringLiteral by rfl,
      show (specToken x).kind = specTokenKind x.kind by rfl, decide_eq_true_eq]
    split
    · apply leaf_spec link _ _ _ _ h h32
      rw [full.decodeNode, ite_eq_left bounds]
      simp only [full.fullFlags_project, Full.Node.inContext]
      rfl
    · apply WP.spec_bind (continue_spec src s q ctx .jsx_attribute_value hm link h ih)
      intro k ok; rw [WP.spec_ok]; exact ok

theorem child_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (link : Linked src.spec s q.context ctx) (h : s.log.Valid)
    (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    child src s q ⦃ next t => jsx.Goal src s q.depth.val (Full.jsxChildRead src.spec
      ctx (Run src q.depth.val) q.pos.val) next t ⦄ := by
  rw [child, Full.jsxChildRead]
  apply WP.spec_bind (Pₘ := fun p : full.JsxEntry × Bool =>
    p = (q.context.jsx_entry, ctx.flags.jsxEntry.goal == .jsxChild))
  · rw [← link.child_eq]
    cases q.context.jsx_entry <;> apply (WP.spec_ok _).mpr <;> rfl
  rintro _ rfl
  simp [-Initial.Doc.scan_child]
  split
  next =>
    obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src q.pos .JsxChild s.mode)
    simp only [specGoal, ← hm] at hs
    simp only [eq, Std.bind_ok, ← hs]
    cases item with
    | Err =>
      simp [failed]
      exact Delivers.done ⟨.refl h, rfl⟩
    | Ok x =>
      have bounds := reader.scanned_bounds (x := x) hs.symm
      simp only [specScan, kind_eq, Std.bind_ok, show specTokenKind .JsxText = .jsxText by rfl,
        show specTokenKind .JsxTextAllWhiteSpaces = .jsxTextAllWhiteSpaces by rfl,
        show (specToken x).kind = specTokenKind x.kind by rfl, decide_eq_true_eq]
      split
      · apply leaf_spec link _ _ _ _ h h32
        rw [full.decodeNode, ite_eq_left bounds]
        simp only [full.fullFlags_project, Full.Node.inContext]
        rfl
      split
      · apply leaf_spec link _ _ _ _ h h32
        rw [full.decodeNode, ite_eq_left bounds]
        simp only [full.fullFlags_project, Full.Node.inContext]
        rfl
      exact child_tail src s q ctx hm link h ih
  next => exact child_tail src s q ctx hm link h ih

end seedbed_typescript.parser.driver.jsx_choice
