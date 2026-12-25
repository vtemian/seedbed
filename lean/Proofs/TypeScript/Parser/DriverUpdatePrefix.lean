import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.DriverUpdateKind
import Spec.TypeScript.Full.AwaitRun
import Spec.TypeScript.Full.PrefixUnaryRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.unary

open Spec.TypeScript

private theorem publish_prefix (src : reader.Input) [src.Fresh] (s u : full.Parser) (ctx : Initial.Context)
    (t : token.Token) (r : Rule) (label : String) (kind : Full.Kind)
    (fields : Full.Node → Full.Fields Full.Node kind.layout) (pos depth : Nat)
    (item : full.Parsed) (v : Full.Node) (tr : Initial.Derivation)
    (h32 : U32.max < Usize.max) (ext : full.Extends s u)
    (bounds : t.span.start.val ≤ item.span.stop.val ∧ item.span.stop.val ≤ src.spec.bytes.length)
    (span : v.span = specSpan item.span) (means : full.Means src.spec u item.id v)
    (tokens : trace.view u.log.entries =
      trace.view s.log.entries ++ (Full.HintReport.atom (specToken t) ++ tr.observed))
    (projects : PrefixProjects t.kind kind fields)
    (quiet : r ≠ .left_hand_side ∧ r ≠ .import_type := by decide) :
    finish u ⟨s.log.live, full.project ctx, t.span, t.kind⟩ (.Ok (.Node item)) ⦃ next out =>
      Delivers src depth (nodePost src s (Full.keywordResult ctx r label kind fields pos
        (specToken t) (.hit v item.span.stop.val tr))) next out ⦄ := by
  let node : full.Node :=
    ⟨⟨t.span.start, item.span.stop⟩, full.project ctx, prefixKind t.kind item.id⟩
  let value := Full.Node.inContext ctx (specSpan node.span) kind (fields v)
  have decode : full.decodeNode src.spec (full.decode src.spec u.nodes.val)
      node = some value :=
    projects _ _ ctx node.span item.id v bounds means
  simp only [finish, prefix_kind_eq, Std.bind_ok, Full.keywordResult, Initial.cutReply, span]
  apply WP.spec_mono (driver.publish_spec (s := u) ext.2.1 h32 decode rfl)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · apply Delivers.done
    exact ⟨ext.trans grow, Or.inl size⟩
  · apply Delivers.done
    refine ⟨ext.trans grow, _, _, _, rfl, ⟨p, rfl, rel⟩, ?_⟩
    rw [same]
    simpa [quiet.1, quiet.2] using tokens

private theorem call_prefix (src : reader.Input) [src.Fresh] (s u : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (t : token.Token) (target : rule.NodeRule) (childCtx : Initial.Context)
    (r : Rule) (label : String) (kind : Full.Kind)
    (fields : Full.Node → Full.Fields Full.Node kind.layout)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken t))
    (sameMode : childCtx.mode = ctx.mode) (plain : plainNode target = true)
    (strict : Full.ranks.strict (rule.decode (.Node target)) = true)
    (projects : PrefixProjects t.kind kind fields) (ext : full.Extends s u)
    (ht : u.log.entries = s.log.entries ++ [trace.blank t])
    (quiet : r ≠ .left_hand_side ∧ r ≠ .import_type := by decide) :
    Delivers src (q.depth.val + 1) (nodePost src s
      (Full.keywordResult ctx r label kind fields q.pos.val (specToken t)
        (nodeRun src.spec q.depth.val target childCtx t.span.stop.val)))
      (.Call (.Node target) { q with pos := t.span.stop, context := full.project childCtx }
        (.UnaryOperand ⟨s.log.live, q.context, t.span, t.kind⟩)) u := by
  let child := { q with pos := t.span.stop, context := full.project childCtx }
  have mode := sameMode.trans (hm.trans (congrArg specMode ext.1.symm))
  apply Delivers.call (Nat.lt_succ_self _)
    (Children.node (q := child) ih target plain mode rfl ext.2.1)
  intro reply out post
  change dispatch.StagePost (NodeValue src.spec) u reply out
    (nodeRun src.spec q.depth.val target childCtx t.span.stop.val) at post
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  cases reply with
  | Err err =>
    cases err with
    | Pending d =>
      simp only [resume, finish]
      exact pending_spec h grow (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [resume, finish, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [result.2]; rfl
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨item, rfl, rel⟩, tokens⟩ := result
    have bounds := reader.scanned_bounds (x := t) hs
    have progress := nodeProgress target strict bounds.2 hit
    have limits := And.intro (bounds.1.trans progress.1.le) progress.2
    rw [rel.1] at limits
    rw [hit, rel.1, hc]
    exact publish_prefix src s out ctx t r label kind fields q.pos.val (q.depth.val + 1)
      item v tr h32 grow limits rel.2.1 rel.2.2 (by simp [tokens, ht]) projects quiet

theorem begin_prefix_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (t : token.Token) (target : rule.NodeRule) (childCtx : Initial.Context)
    (r : Rule) (label : String) (kind : Full.Kind)
    (fields : Full.Node → Full.Fields Full.Node kind.layout)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken t))
    (sameMode : childCtx.mode = ctx.mode) (plain : plainNode target = true)
    (strict : Full.ranks.strict (rule.decode (.Node target)) = true)
    (projects : PrefixProjects t.kind kind fields)
    (quiet : r ≠ .left_hand_side ∧ r ≠ .import_type := by decide) :
    begin_prefix s q t target (full.project childCtx) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Full.keywordResult ctx r label kind fields q.pos.val (specToken t)
          (nodeRun src.spec q.depth.val target childCtx t.span.stop.val))) next u ⦄ := by
  simp only [begin_prefix, trace.Trace.checkpoint, Std.bind_ok]
  step with trace.Trace.push_entries s.log t h as ⟨result, log, push⟩
  rcases push with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
  rw [WP.spec_ok]
  exact call_prefix src s {s with log} q ctx t target childCtx r label kind fields
    hm hc h h32 ih hs sameMode plain strict projects (full.Extends.append_log hv ht) ht quiet

theorem symbol_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (t : token.Token) (target : rule.NodeRule) (childCtx : Initial.Context)
    (r : Rule) (label : String) (op : TokenKind)
    (valid : op ∈ [TokenKind.increment, .decrement, .plus, .minus, .tilde, .bang])
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken t))
    (sameMode : childCtx.mode = ctx.mode) (plain : plainNode target = true)
    (strict : Full.ranks.strict (rule.decode (.Node target)) = true)
    (key : specTokenKind t.kind = op)
    (quiet : r ≠ .left_hand_side ∧ r ≠ .import_type := by decide) :
    begin_prefix s q t target (full.project childCtx) ⦃ next u =>
      Delivers src (q.depth.val + 1) (nodePost src s
        (Full.prefixResult ctx r label op valid q.pos.val (specToken t)
          (nodeRun src.spec q.depth.val target childCtx t.span.stop.val))) next u ⦄ := by
  exact begin_prefix_spec src s q ctx t target childCtx r label .prefixUnaryExpression
    (fun v => .token op valid (.child v .nil)) hm hc h h32 ih hs sameMode plain strict
    (PrefixProjects.symbol valid key) quiet

end seedbed_typescript.parser.driver.unary
