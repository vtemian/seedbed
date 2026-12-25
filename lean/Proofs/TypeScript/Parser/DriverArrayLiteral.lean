import Proofs.TypeScript.Parser.DriverArrayLiteralClose
import Proofs.TypeScript.Parser.DriverNodeRun
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array

open Spec.TypeScript

def Form.rule : Form → rule.NodeRule
  | .Array => .ArrayLiteral
  | .Object => .ObjectLiteral

private def openToken : Form → token.TokenKind
  | .Array => .LeftBracket
  | .Object => .LeftBrace

private def itemsRule : Form → rule.ItemsRule
  | .Array => .ArrayElements
  | .Object => .PropertyList

private def itemsRun (f : Form) (src : Full.Read.Input) (d : Nat) (ctx : Initial.Context) :
    Nat → Initial.Reply (Initial.Items Full.Node) :=
  match f with
  | .Array => Full.Read.run (Full.incremental Full.driverRules) src d .array_elements ctx
  | .Object => Full.Read.run (Full.incremental Full.driverRules) src d .property_list ctx

private theorem opening_eq (f : Form) : opening f = ok (openToken f) := by
  cases f <;> rfl

private theorem openToken_eq (f : Form) : specTokenKind (openToken f) = f.target.opening := by
  cases f <;> rfl

private theorem items_rule_eq (f : Form) : items_rule f = ok (itemsRule f) := by
  cases f <;> rfl

variable {src : Full.Read.Input} {d pos : Nat} {ctx : Initial.Context} {s t : full.Parser} {v : Reply}

private theorem post_items (f : Form) :
    dispatch.StagePost (EntryRel src pos (rule.decode (.Items (itemsRule f)))) s v t
      (Full.Read.run (Full.incremental Full.driverRules) src d
        (rule.decode (.Items (itemsRule f))) ctx pos) ↔
    dispatch.StagePost (dispatch.ItemsValue src) s v t (itemsRun f src d ctx pos) := by
  cases f <;> rfl

private theorem items_span (f : Form) {items : Initial.Items Full.Node}
    {stop : Nat} {tr : Initial.Derivation}
    (hit : itemsRun f src d ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ := by
  cases f with
  | Array =>
    exact Full.incremental_array_elements_span (extra := Full.driverRules) (d := d)
      (src := src) (ctx := ctx) hit
  | Object =>
    exact Full.incremental_property_list_span (extra := Full.driverRules) (d := d)
      (src := src) (ctx := ctx) hit

private theorem run_literal (f : Form) (d : Nat) :
    nodeRun src (d + 1) f.rule ctx pos =
      Full.collectionReply f.target src ctx pos (itemsRun f src d ctx) := by
  cases f with
  | Array => exact Full.run_incremental_array_literal (extra := Full.driverRules) (ctx := ctx) d rfl
  | Object => exact Full.run_incremental_object_literal (extra := Full.driverRules) (ctx := ctx) d rfl

private theorem after_elements_spec (src : reader.Input) [src.Fresh] (s t u : full.Parser) (q : full.Request)
    (f : Form) (ctx : Initial.Context) (left : token.Token) (multi : Bool) (r : Reply)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ [trace.blank left]) (lo : left.span.start.val ≤ left.span.stop.val)
    (post : dispatch.StagePost (dispatch.ItemsValue src.spec) t r u
      (itemsRun f src.spec q.depth.val ctx left.span.stop.val)) :
    after_elements src u ⟨f, s.log.live, left.span, q.context, multi⟩ r ⦃ next out =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Initial.markReply f.target.rule f.target.label.val q.pos.val
          (Initial.prependReply {tokens := [specToken left]}
            (Full.collectionFinish f.target src.spec ctx left.span.start.val multi
              (Initial.cutReply left.span.stop.val
                (itemsRun f src.spec q.depth.val ctx left.span.stop.val)))))) next out ⦄ := by
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [after_elements]
      apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [after_elements, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨items, rfl, rel⟩, tokens⟩ := reply
    have start : left.span.stop.val = items.span.start.val :=
      (congrArg Span.start (items_span f hit)).symm.trans
        (congrArg Span.start rel.span)
    have lower : left.span.start.val ≤ items.span.stop.val := by
      apply Nat.le_trans lo
      rw [start]
      exact rel.bounds.1
    rw [hit, rel.1]
    simp only [Initial.cutReply, Full.collectionFinish_hit, Full.prependReply_append]
    let head : Literal := ⟨f, s.log.live, left.span, q.context, multi⟩
    apply WP.spec_mono (close_spec src u head items ctx (v := v)
      (hm.trans (congrArg specMode grow.1.symm)) hc grow.2.1 h32 lower ⟨rfl, rel.2⟩)
    rintro ⟨next, out⟩ ⟨result, rfl, closed⟩
    apply Delivers.done
    refine dispatch.StagePost.tagged ?_ _ _ _ (by cases f <;> decide)
    refine dispatch.StagePost.prepend grow ?_ Full.collectionClose_committed
      Full.collectionClose_settled closed
    simp [tokens, ht]

theorem literal_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (f : Form)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    literal src s q f ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (nodeRun src.spec (q.depth.val + 1) f.rule ctx q.pos.val)) next t ⦄ := by
  rw [run_literal f q.depth.val, Full.collectionReply]
  unfold literal
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok left =>
    have bounds := reader.scanned_bounds (x := left) hs.symm
    simp only [specScan, opening_eq, Std.bind_ok, kind_ne, openToken_eq,
      show (specToken left).kind = specTokenKind left.kind by rfl,
      show (specToken left).span.stop = left.span.stop.val by rfl]
    by_cases hl : specTokenKind left.kind = f.target.opening
    case neg =>
      simp only [ite_eq_right hl, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hl, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src left.span.stop .Normal s.mode)
    intro peek hp
    simp only [specGoal, ← hm] at hp
    rw [← hp]
    cases peek with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨.refl h, rfl⟩
    | Ok first =>
      simp only [specScan, trace.Trace.checkpoint, yield_expression.preceding_line_break_eq, Std.bind_ok]
      step with trace.Trace.push_entries s.log left h as ⟨r, log, pushed⟩
      rcases pushed with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      let t := { s with log }
      let child := { q with pos := left.span.stop }
      simp only [items_rule_eq, Std.bind_ok, WP.spec_ok]
      apply Delivers.call (Nat.lt_succ_self _)
        (ih t child (.Items (itemsRule f)) ctx rfl hm (by cases f <;> exact hc) hv)
      intro reply u post
      rw [resume]
      exact after_elements_spec src s t u q f ctx left (specToken first).precedingLineBreak
        reply hm hc h h32 (full.Extends.append_log hv ht) ht bounds.1 ((post_items f).mp post)

end seedbed_typescript.parser.driver.array
