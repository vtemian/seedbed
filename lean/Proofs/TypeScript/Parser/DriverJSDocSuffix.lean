import Proofs.TypeScript.Parser.DriverJSDocLeave
import Proofs.TypeScript.Parser.DriverCursorCarry
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.JSDocTypedRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

theorem reader.Input.with_entry_eq (src : reader.Input) (pos : Usize) :
    src.with_entry pos = ok (src.entered pos) := by
  rcases src with ⟨_, _ | _⟩ <;> rfl

namespace driver.jsdoc_type

open Spec.TypeScript

structure Ready (src : reader.Input) (s : full.Parser) (head : Head) (ctx : Initial.Context) : Prop where
  mode : ctx.mode = specMode s.mode
  context : head.q.context = full.project ctx
  saved : head.saved = s.log.live
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children (src.entered head.q.pos) head.q.depth.val

abbrev inside (src : reader.Input) (head : Head) := src.spec.entered head.q.pos.val

abbrev calls (src : reader.Input) (head : Head) :=
  Full.Read.run (Full.incremental Full.driverRules) (inside src head) head.q.depth.val

abbrev finish (src : reader.Input) (head : Head) (ctx : Initial.Context) (a : Initial.Reply Full.Node) :=
  Initial.bindReply a (Full.jsdocEqual (inside src head) ctx)

abbrev returns (src : reader.Input) (s : full.Parser) (head : Head) (ctx : Initial.Context)
    (a : Initial.Reply Full.Node) :=
  Delivers src (head.q.depth.val + 1) (cursorPost src head.q.pos.val s (src.spec.leave ctx.mode a))

def Complete (src : reader.Input) (s : full.Parser) (head : Head) (a : Initial.Reply Full.Node)
    (next : Step) (t : full.Parser) : Prop :=
  ∃ r, next = .Done r ∧ cursorPost src head.q.pos.val s a r t

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
    {item : cursor.Read} {value : Full.Node} {tr : Initial.Derivation}

theorem Ready.modeAt (a : Ready src s head ctx) (ext : full.Extends s t) :
    ctx.mode = specMode t.mode :=
  a.mode.trans (congrArg specMode ext.1.symm)

private theorem publish_equal (a : Ready src s head ctx) (ext : full.Extends s t)
    (valid : item.Valid src.spec.bytes head.q.pos.val t value item.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens)
    (eq : token.Token)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, (inside src head).entry⟩
      (inside src head).bytes item.stop.val .normal = .ok (specToken eq)) :
    (do let (r, log) ← trace.Trace.push t.log eq
        match r with
        | .Ok _ => publish { t with log } ⟨⟨item.node.span.start, eq.span.stop⟩, head.q.context,
            .JsDocOptionalType item.node.id⟩
        | .Err e => do let k ← failed e; ok (k, { t with log })) ⦃ next u => Complete src s head
      (Initial.prependReply tr (.hit (Full.Node.jsdocOptional ctx value (some (specToken eq)))
        eq.span.stop.val ⟨[specToken eq], [⟨.jsdoc_parameter_type, "optional", item.stop.val,
          eq.span.stop.val⟩]⟩)) next u ⦄ := by
  step with trace.Trace.trace_push_spec t.log eq ext.2.1 as ⟨r, log, hp⟩
  rcases hp with ⟨rfl, rfl, size⟩ | ⟨rfl, hv, _, tokens⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, ext, Or.inr (size ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1))⟩
  let node : full.Node := ⟨⟨item.node.span.start, eq.span.stop⟩, head.q.context,
    .JsDocOptionalType item.node.id⟩
  let built := Full.Node.jsdocOptional ctx value (some (specToken eq))
  have more := full.Extends.append_log (s := t) hv tokens
  have limits := (reader.scan_valid hs).1.1.bounds
  have bounds : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ src.spec.bytes.length := ⟨valid.start_le.trans limits.1, limits.2⟩
  have means := valid.node_rel.2.2
  unfold full.Means at means
  have hd : full.decodeNode src.spec.bytes (full.decode src.spec.bytes t.nodes.val) node =
      some built := by
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, a.context, means, built, Full.Node.jsdocOptional, valid.node_rel.2.1]
    rfl
  have span : built.span = specSpan node.span := by
    simp only [built, Full.Node.jsdocOptional, valid.node_rel.2.1]
    rfl
  apply WP.spec_mono (driver.publish_spec (s := { t with log }) hv a.wide hd span)
  rintro ⟨next, u⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
  · exact ⟨_, rfl, (ext.trans more).trans grow, Or.inl size⟩
  refine ⟨_, rfl, (ext.trans more).trans grow, _, _, _, rfl, Or.inl ⟨p, rfl, rel⟩, ?_⟩
  simp [same, tokens, ht, Initial.Derivation.append]

theorem Ready.optional_spec (a : Ready src s head ctx) (ext : full.Extends s t)
    (valid : item.Valid src.spec.bytes head.q.pos.val t value item.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    optional src t head item ⦃ next u => Complete src s head
      (Initial.prependReply tr (Full.jsdocEqual (inside src head) ctx value item.stop.val)) next u ⦄ := by
  simp only [optional, reader.Input.with_entry_eq, Std.bind_ok, Full.jsdocEqual, inside]
  apply WP.spec_bind (reader.scan_doc_spec (src.entered head.q.pos) item.stop .Normal t.mode)
  intro x hs
  simp only [specGoal, ← a.modeAt ext, reader.Input.entered_spec] at hs
  rw [← hs]
  cases x with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, ext, rfl⟩
  | Ok eq =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken eq).kind = specTokenKind eq.kind by rfl,
      show specTokenKind .Equal = .equal by rfl,
      show (specToken eq).span.stop = eq.span.stop.val by rfl]
    by_cases hk : specTokenKind eq.kind = .equal
    · simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      exact publish_equal a ext valid ht eq hs.symm
    simp only [ite_eq_right hk, ↓reduceIte]
    apply WP.spec_bind valid.done_spec
    rintro k ⟨v, rfl, result⟩
    rw [WP.spec_ok]
    refine ⟨_, rfl, ext, _, _, _, rfl, result, ?_⟩
    simp [ht, Initial.Derivation.append]

end driver.jsdoc_type
end seedbed_typescript.parser
