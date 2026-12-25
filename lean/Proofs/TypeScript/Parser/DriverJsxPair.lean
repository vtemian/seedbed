import Proofs.TypeScript.Parser.DriverJsxPairClose
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_pair

open Spec.TypeScript

open seedbed_typescript.parser.driver.jsx

private def nested (src : reader.Input) (head : Open) (ctx : Initial.Context)
    (v : Full.Node) : Initial.Context :=
  ctx.enter (.jsx (.child (if head.name.isSome then v.jsxName.jsxKey src.spec.bytes else [])))

private def childRequest (head : Open) : full.Request :=
  let entry := match head.name with | some i => full.JsxEntry.Parent i | none => .Child
  { head.lead.q with pos := head.tag.span.stop, context := { head.lead.q.context with jsx_entry := entry } }

private theorem child_link {src : reader.Input} {t : full.Parser} {head : Open}
    {ctx : Initial.Context} {v : Full.Node} (valid : head.Valid src.spec.bytes t ctx v) :
    Linked src.spec.bytes t (childRequest head).context (nested src head ctx v) := by
  have kind := valid.kind
  cases e : head.name with
  | none =>
    rw [e] at kind
    have hc : head.lead.q.context = full.project ctx := kind
    simp only [childRequest, nested, e, hc]
    exact Linked.empty t ctx
  | some i =>
    rw [e] at kind
    obtain ⟨parent, means, shape, _⟩ := kind
    refine Linked.parent ?_ ?_ means shape
    · cases parent <;> simp only [childRequest, *] <;> rfl
    · simp only [nested, e]; rfl

private theorem close_eq {src : reader.Input} {t : full.Parser} {head : Open} {ctx : Initial.Context}
    {v : Full.Node} {ids : full.Items} (valid : head.Valid src.spec.bytes t ctx v) :
    let c := closing src head ctx v
    after_children t head (.Ok (.Items ids)) = ok (.Call (.Node c.1)
      { head.lead.q with pos := ids.span.stop, context := full.project c.2 }
      (.Jsx (.Close head ids)), t) := by
  have kind := valid.kind
  cases e : head.name with
  | none =>
    rw [e] at kind
    have hc : head.lead.q.context = full.project ctx := kind
    simp only [closing, after_children, e, hc, Std.bind_ok]
    rw [← e]
    rfl
  | some i =>
    rw [e] at kind
    obtain ⟨link, _⟩ := kind
    cases link <;> simp only [closing, after_children, *, Std.bind_ok] <;> rw [← e] <;> rfl

private theorem children_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Open)
    (ctx : Initial.Context) (v : Full.Node) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode t.mode) (h : s.log.Valid) (wide : U32.max < Usize.max)
    (ih : Children src head.lead.q.depth.val) (saved : head.lead.saved = s.log.live)
    (ext : full.Extends s t) (seen : Trace s t tr) (valid : head.Valid src.spec.bytes t ctx v) :
    let q := childRequest head
    let childCtx := nested src head ctx v
    let c := closing src head ctx v
    let read := Run src q.depth.val
    children head ⦃ next => jsx.Goal src s q.depth.val (Initial.prependReply tr
      (Initial.bindReply (read .jsx_children childCtx q.pos.val) fun xs pos =>
        finish src head ctx v xs pos (nodeRun src.spec q.depth.val c.1 c.2 pos))) next t ⦄ := by
  intro q childCtx c read
  have eq : children head = ok (.Call (.Items .JsxChildren) q (.Jsx (.Children head))) := by
    cases e : head.name <;> simp only [children, q, childRequest, e, Std.bind_ok] <;>
      rw [← e] <;> rfl
  rw [eq, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (ih t q (.Items .JsxChildren) childCtx rfl hm (child_link (src := src) valid) ext.2.1)
  intro r u post
  change relatedPost (dispatch.ItemsValue src.spec) t (read .jsx_children childCtx q.pos.val)
    r u at post
  obtain ⟨more, reply⟩ := post
  have grow := ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [resume, resume_jsx, after_children, saved]
      apply pending_node h grow
      rw [reply.2]; rfl
    | Parse e =>
      cases e
      case Miss =>
        simp only [resume, resume_jsx, after_children, saved]
        apply reject h grow
        rw [reply.2]; rfl
      all_goals simp only [resume, resume_jsx, after_children, WP.spec_ok]; apply Delivers.done
      all_goals refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok x =>
    obtain ⟨xs, _, last, hit, ⟨ids, rfl, items⟩, tokens⟩ := reply
    have order := (Full.Read.run_hit_le hit).trans items.1.le
    have next := close_spec src s u head ctx v ids xs (tr.append last) h wide ih
      (hm.trans (congrArg specMode more.1.symm)) saved grow (concat seen tokens)
      (valid.grow more) ⟨rfl, items.2⟩ order
    rw [resume, resume_jsx, close_eq (src := src) (valid.grow more), WP.spec_ok, hit, items.1,
      Full.import_bind_hit, Full.prependReply_append]
    exact next

theorem fragment_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx) (h : s.log.Valid)
    (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    let call := Run src q.depth.val
    start s q .Fragment ⦃ next => jsx.Goal src s q.depth.val (Initial.bindReply
      (call .jsx_opening_fragment ctx q.pos.val)
      (Full.jsxFragmentAfter ctx call q.pos.val)) next s ⦄ := by
  intro call
  simp only [start, trace.Trace.checkpoint, strip_plain hc, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _) (ih s q (.Node .JsxOpeningFragment) ctx rfl hm hc h)
  intro r t answer
  change nodePost src s (call .jsx_opening_fragment ctx q.pos.val) r t at answer
  obtain ⟨ext, result⟩ := answer
  cases r with
  | Err e =>
    rw [resume, resume_jsx, after_open, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e with
    | Pending => exact ⟨result.1, by rw [result.2]; rfl⟩
    | Parse p =>
      cases p
      case Miss => exact ⟨result.1, by rw [result.2]; rfl⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨item, rfl, rel⟩, seen⟩ := result
    let openTag : Open := ⟨⟨q, s.log.live⟩, item, none⟩
    rw [hit, rel.1, Full.import_bind_hit]
    simp only [resume, resume_jsx, after_open, Std.bind_ok, ↓reduceIte]
    apply WP.spec_bind (children_spec src s t openTag ctx v tr
      (hm.trans (congrArg specMode ext.1.symm)) h wide ih rfl ext seen
      ⟨⟨rfl, rel.2⟩, hc⟩)
    intro k ok; rw [WP.spec_ok]; exact ok

def opened (src : reader.Input) (q : full.Request) (ctx : Initial.Context) (single : Bool) :=
  let read := Run src q.depth.val
  let first := read .jsx_opening_element ctx q.pos.val
  if single then Full.jsxOnlySelf first
  else Initial.bindReply first (Full.jsxAfterOpen src.spec.bytes ctx read)

theorem element_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (single : Bool) (hm : ctx.mode = specMode s.mode)
    (hc : if single then q.context = full.project ctx else Linked src.spec.bytes s q.context ctx)
    (h : s.log.Valid) (wide : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start s q (if single then .Single else .Element) ⦃ next =>
      jsx.Goal src s q.depth.val (opened src q ctx single) next s ⦄ := by
  let inner := { q with context := full.project ctx }
  let target := if single then Target.Single else Target.Element
  have context : strip q = ok inner := by
    cases single
    · exact Linked.strip_eq hc
    · have eq : q.context = full.project ctx := hc
      rw [strip_plain eq]; simp [inner, ← eq]
  have first : start s q target = ok (.Call (.Node .JsxOpeningElement) inner
      (.Jsx (.Pair ⟨q, s.log.live⟩ target))) := by
    cases single <;> simp [target, start, trace.Trace.checkpoint, context]
  rw [first, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _) (ih s inner (.Node .JsxOpeningElement) ctx rfl hm rfl h)
  intro r t answer
  change nodePost src s (Run src q.depth.val .jsx_opening_element ctx q.pos.val) r t at answer
  obtain ⟨ext, result⟩ := answer
  dsimp only [opened]
  cases r with
  | Err e =>
    simp only [resume, resume_jsx, after_open, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e with
    | Pending => exact ⟨result.1, by rw [result.2]; cases single <;> rfl⟩
    | Parse p =>
      cases p
      case Miss => exact ⟨result.1, by rw [result.2]; cases single <;> rfl⟩
      case TooLarge => exact result
      all_goals rw [result]; cases single <;> rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨item, rfl, rel⟩, seen⟩ := result
    obtain ⟨kind, shape, len⟩ := Full.jsxOpen_shape hit
    rw [hit, rel.1]
    rcases kind with regular | self
    · obtain ⟨sp, c, id, args, attrs, node, key⟩ := jsx_key.opening_node rel.2.2 regular
      cases single
      · let openTag : Open := ⟨⟨q, s.log.live⟩, item, some id⟩
        simp only [target, resume, resume_jsx, after_open, node, Std.bind_ok, Full.import_bind_hit,
          Full.jsxAfterOpen, regular, Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (children_spec src s t openTag ctx v tr
          (hm.trans (congrArg specMode ext.1.symm)) h wide ih rfl ext seen
          ⟨⟨rfl, rel.2⟩, Linked.grow hc ext, key, shape, len⟩)
        intro k ok; rw [WP.spec_ok]; exact ok
      · simp only [target, resume, resume_jsx, after_open, node, Std.bind_ok, ↓reduceIte]
        apply reject h ext
        simp [Full.jsxOnlySelf, regular]
    · obtain ⟨sp, c, id, args, attrs, node⟩ := jsx_key.single_node rel.2.2 self
      cases single <;> simp [target, resume, resume_jsx, after_open, node, Full.jsxAfterOpen,
        self, Full.jsxOnlySelf, Initial.bindReply, Initial.Derivation.append]
      all_goals exact Delivers.done ⟨ext, v, _, tr, rfl, ⟨item, rfl, rfl, rel.2⟩, seen⟩

end seedbed_typescript.parser.driver.jsx_pair
