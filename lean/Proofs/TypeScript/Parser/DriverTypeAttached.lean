import Proofs.TypeScript.Parser.DriverPending
import Proofs.TypeScript.Parser.DriverYieldLex
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.TypeReferenceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_reference

open Spec.TypeScript

structure Ready (src : reader.Input) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (subjectNode : Full.Node) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : head.inner.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src head.inner.depth.val
  saved : head.saved = s.log.live
  ext : full.Extends s t
  bounds : head.start.val ≤ head.inner.pos.val ∧ head.inner.pos.val ≤ src.spec.bytes.length
  means : full.Means src.spec t head.name subjectNode
  tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed

abbrev arguments (src : reader.Input) (head : Head) (ctx : Initial.Context) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec head.inner.depth.val
    .type_arguments ctx head.inner.pos.val

abbrev result (head : Head) (ctx : Initial.Context) (subjectNode : Full.Node)
    (first : Initial.Derivation) :=
  Full.namedTypeFinish ctx head.query head.start.val subjectNode head.inner.pos.val first

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {subjectNode : Full.Node} {first : Initial.Derivation}

private def built (head : Head) (stop : Usize) (args : Option full.Items) : full.Node :=
  ⟨⟨head.start, stop⟩, head.inner.context,
    if head.query then .TypeQuery head.name args else .TypeReference head.name args⟩

private theorem finish_eq (t : full.Parser) (head : Head) (stop : Usize)
    (args : Option full.Items) :
    finish t head stop args = publish t (built head stop args) := by
  cases h : head.query <;> simp only [finish, built, h, Bool.false_eq_true, ↓reduceIte,
    Std.bind_ok]

theorem Ready.finish_spec [src.Fresh] (h : Ready src s t head ctx subjectNode first)
    (u : full.Parser) (stop : Usize) (args : Option full.Items) (xs : Option Full.Delimited)
    (last : Initial.Derivation) (ext : full.Extends t u)
    (bounds : head.start.val ≤ stop.val ∧ stop.val ≤ src.spec.bytes.length)
    (resolved : full.resolveOptionalItems src.spec
      (full.decode src.spec u.nodes.val) args = some (xs.map Full.Delimited.items))
    (seen : trace.view u.log.entries = trace.view t.log.entries ++ last.observed) :
    finish u head stop args ⦃ next out => Delivers src (head.inner.depth.val + 1)
      (nodePost src s (.hit (Full.namedTypeNode ctx head.query head.start.val subjectNode xs stop.val)
        stop.val (first.append last))) next out ⦄ := by
  have means := h.means.grow (b := u) ext.2.2.1
  unfold full.Means at means
  have hd : full.decodeNode src.spec (full.decode src.spec u.nodes.val)
      (built head stop args) =
        some (Full.namedTypeNode ctx head.query head.start.val subjectNode xs stop.val) := by
    erw [full.decodeNode, ite_eq_left bounds]
    cases query : head.query <;>
      simp only [built, query, Bool.false_eq_true, ↓reduceIte, h.context, means, resolved,
        Full.namedTypeNode] <;> rfl
  have span : (Full.namedTypeNode ctx head.query head.start.val subjectNode xs stop.val).span =
      specSpan (built head stop args).span := by
    cases head.query <;> rfl
  rw [finish_eq]
  apply WP.spec_mono (publish_spec (s := u) ext.2.1 h.wide hd span)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact Delivers.done ⟨(h.ext.trans ext).trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨(h.ext.trans ext).trans grow, _, _, _, rfl, ⟨p, rfl, rel⟩, ?_⟩
  simp [same, seen, h.tokens]

theorem Ready.absent_spec [src.Fresh] (h : Ready src s t head ctx subjectNode first) (u : full.Parser)
    (more : full.Extends t u) (same : u.log.entries = t.log.entries) :
    finish u head head.inner.pos none ⦃ next out => Delivers src (head.inner.depth.val + 1)
      (nodePost src s (result head ctx subjectNode first (.fail .miss))) next out ⦄ :=
  h.finish_spec u head.inner.pos none none {} more h.bounds rfl (by simp [same])

theorem Ready.call_spec [src.Fresh] (h : Ready src s t head ctx subjectNode first) :
    Delivers src (head.inner.depth.val + 1)
      (nodePost src s (result head ctx subjectNode first (arguments src head ctx)))
      (.Call (.Delimited .TypeArguments) head.inner (.Types (.Attached head))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t head.inner (.Delimited .TypeArguments) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.DelimitedValue src.spec) t r u
    (arguments src head ctx) at post
  obtain ⟨more, reply⟩ := post
  have grow := h.ext.trans more
  simp only [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_arguments, h.saved]
      exact pending_spec h.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [reply.2]
        exact h.absent_spec u more reply.1
      all_goals
        simp only [after_arguments, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, ⟨span, items, rfl, rel⟩, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type_arguments) rfl h.bounds.2 hit
    rw [rel.cursor] at progress
    rw [hit, rel.cursor]
    let owner := if head.query then Rule.type_query else Rule.type_reference
    let last := { tr with marks :=
      ⟨owner, "arguments", head.inner.pos.val, span.stop.val⟩ :: tr.marks }
    refine h.finish_spec u span.stop (some items) (some v) last more
      ⟨h.bounds.1.trans progress.1.le, rel.bound⟩ ?_
        (by unfold last owner; cases head.query <;> simpa using tokens)
    rw [full.resolveOptionalItems, rel.inner.2]
    rfl

private theorem attach_eq (query : Bool) (x : token.Token) :
    attach query x = ok (Full.namedTypeAttach query (specToken x)) := by
  simp only [attach, yield_expression.preceding_line_break_eq, kind_eq, Std.bind_ok,
    Full.namedTypeAttach, show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .Less = .less by rfl]
  by_cases hk : specTokenKind x.kind = .less <;> cases query <;>
    cases (specToken x).precedingLineBreak <;> simp [hk]

theorem Ready.tail_spec [src.Fresh] (h : Ready src s t head ctx subjectNode first) :
    tail src t head ⦃ next out => Delivers src (head.inner.depth.val + 1)
      (nodePost src s (result head ctx subjectNode first (Full.namedTypeArguments src.spec
        ctx head.query head.inner.pos.val (arguments src head ctx)))) next out ⦄ := by
  unfold tail Full.namedTypeArguments
  apply WP.spec_bind (reader.scan_doc_spec src head.inner.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, attach_eq, Std.bind_ok]
    cases Full.namedTypeAttach head.query (specToken x) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact h.absent_spec t (.refl h.ext.2.1) rfl
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      exact h.call_spec

end seedbed_typescript.parser.driver.type_reference
