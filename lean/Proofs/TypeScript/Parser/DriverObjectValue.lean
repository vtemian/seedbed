import Proofs.TypeScript.Parser.DriverObjectReady
import Proofs.TypeScript.Parser.DriverPublish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_data

open Spec.TypeScript object_entry

def field (ctx : Initial.Context) (start : Usize) (mods : Modifiers) (key : Full.Node)
    (f : full.ObjectField) : Full.ObjectField :=
  ⟨start.val, mods, key, full.objectQuestion (full.project ctx) f.question,
    full.objectBang (full.project ctx) f.bang⟩

def answer (src : reader.Input) (head : Head) (ctx : Initial.Context) (mods : Modifiers)
    (key : Full.Node) : Initial.Reply Full.Node :=
  Full.dataValue ctx head.q.pos.val (call src head.q) (field ctx head.start mods key head.field)
    (full.objectEqual (full.project ctx) head.equal)

structure Operand (src : reader.Input) (s t : full.Parser) (head : Head) (ctx : Initial.Context)
    (mods : Modifiers) (key : Full.Node) (first : Initial.Derivation) (pos : Nat)
    : Prop extends Ready src s t head.q ctx first where
  saved : head.saved = s.log.live
  before : pos ≤ head.q.pos.val
  lo : head.start.val ≤ head.q.pos.val
  hi : head.q.pos.val ≤ src.spec.bytes.length
  groups : Mods src.spec t head.mods mods
  resolved : full.Means src.spec t head.field.name key

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {q : full.Request}
  {ctx : Initial.Context} {mods : Modifiers} {key : Full.Node} {first : Initial.Derivation}
  {pos : Nat} {item : cursor.Read} {v : Full.Node}

private theorem publish_value [src.Fresh] (h : Operand src s t head ctx mods key first pos)
    (stop : Usize) (node : full.Node) (value : Full.Node)
    (hd : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
      node = some value)
    (span : value.span = specSpan node.span) (lo : pos ≤ node.span.stop.val)
    (gap : node.span.stop.val ≤ stop.val) (hi : stop.val ≤ src.spec.bytes.length) :
    cursor.publish t node stop ⦃ next out => Data src s head.q pos
      (.hit value stop.val first) next out ⦄ := by
  apply WP.spec_mono (cursor.publish_spec h.ext.2.1 h.wide hd span lo gap hi)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨result, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans grow, Or.inl size⟩
  exact Delivers.done ⟨h.ext.trans grow, _, _, _, rfl, rel, by rw [same]; exact h.tokens⟩

theorem build_spec [src.Fresh] (h : Operand src s t head ctx mods key first pos)
    (valid : item.Valid src.spec head.q.pos.val t v item.stop.val) :
    build t head item ⦃ next out => Data src s head.q pos
      (.hit ((field ctx head.start mods key head.field).build ctx item.stop.val v
        (full.objectEqual (full.project ctx) head.equal)) item.stop.val first) next out ⦄ := by
  have hm := h.groups
  have hk := h.resolved
  have hv := valid.node_rel.2.2
  unfold Mods at hm
  unfold full.Means at hk hv
  have before := h.before.trans valid.lo
  have after := h.lo.trans valid.lo
  rw [build]
  cases head.equal with
  | none =>
    simp only [Std.bind_ok, field, full.objectEqual, Option.map_none, Full.ObjectField.build, valid.node_rel.2.1]
    refine publish_value h item.stop ⟨⟨head.start, item.node.span.stop⟩, head.q.context,
      .PropertyAssignment head.mods head.field item.node.id⟩ _ ?_ rfl before valid.gap valid.bound
    rw [full.decodeNode, ite_eq_left ⟨after, valid.gap.trans valid.bound⟩]
    simp only [h.context, full.resolveObjectValue, hm, hk, hv]
    rfl
  | some e =>
    simp only [Std.bind_ok, field, full.objectEqual, Option.map_some, Full.ObjectField.build]
    refine publish_value h item.stop ⟨⟨head.start, item.stop⟩, head.q.context,
      .ShorthandPropertyAssignment head.mods head.field (some e) (some item.node.id)⟩ _ ?_ rfl (before.trans valid.gap) (Nat.le_refl _) valid.bound
    rw [full.decodeNode, ite_eq_left ⟨after.trans valid.gap, valid.bound⟩]
    simp only [h.context, full.resolveShortValue, hm, hk, full.resolveOptional, hv]
    rfl

abbrev child (q : full.Request) := {q with context := {q.context with
  allow_in := true, allow_arrow_return := true}}

theorem step_spec [src.Fresh] (h : Operand src s t head ctx mods key first pos) :
    Data src s head.q pos (Initial.prependReply first (answer src head ctx mods key))
      (.Call (.Node .AssignmentExpression) (child head.q) (.Signatures (.FieldValue head))) t := by
  let c := (ctx.enter .allowIn).enter .freshAssignment
  have hc : (child head.q).context = full.project c := by simp only [h.context]; rfl
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t (child head.q) (.Node .AssignmentExpression) c rfl h.mode hc h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec head.q.pos.val) t r u
    (call src head.q .assignment_expression c head.q.pos.val) at post
  obtain ⟨more, result⟩ := post
  have ext := h.ext.trans more
  unfold c at result
  simp only [resume, resume_signature, after_value, answer, Full.dataValue]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [h.saved]
      exact cursor_pending_spec h.valid ext (by rw [result.2]; rfl)
    | Parse e =>
      cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok] <;> apply Delivers.done <;>
        refine ⟨ext, ?_⟩
      case Miss => rw [result.2]; rfl
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, rel, tokens⟩ := result
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    rw [hit, valid.end_eq, Full.import_cut_hit, Full.import_bind_hit, Full.prependReply_append]
    simp only [unpack, Std.bind_ok]
    have ready : Operand src s u head ctx mods key (first.append tr) pos :=
      ⟨h.toReady.grow more tokens, h.saved, h.before, h.lo, h.hi, h.groups.grow more,
        h.resolved.grow more.2.2.1⟩
    simp only [Initial.prependReply, show ∀ x : Initial.Derivation, x.append {} = x by
      intro x; simp [Initial.Derivation.append]]
    exact build_spec ready valid.normalized

theorem operand_spec [src.Fresh] {lead : Lead} {f : full.ObjectField} {marker : token.Token} {p : Nat}
    (h : Ready src s t lead.q ctx first) (saved : lead.saved = s.log.live)
    (hm : Mods src.spec t lead.mods mods)
    (resolved : full.Means src.spec t f.name key) (equal : Option text.Span)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes p .normal = .ok (specToken marker))
    (before : pos ≤ p) (lo : lead.start.val ≤ p) :
    operand t lead f marker equal ⦃ next u => Data src s lead.q pos
      (Initial.prependReply (first.append {tokens := [specToken marker]})
        (Full.dataValue ctx marker.span.stop.val (call src lead.q)
          (field ctx lead.start mods key f) (full.objectEqual (full.project ctx) equal))) next u ⦄ := by
  have bounds := (reader.scan_valid hs).1.1.bounds
  unfold operand
  step with trace.Trace.push_entries t.log marker h.ext.2.1 as ⟨r, log, push⟩
  rcases push with ⟨rfl, rfl, top⟩ | ⟨rfl, valid, _, tokens⟩
  · simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, Or.inr (top ▸ (show t.log.live.val ≤ t.log.slots.val.length
      from h.ext.2.1))⟩
  let head : Head :=
    ⟨{lead.q with pos := marker.span.stop}, lead.saved, lead.start, lead.mods, f, equal⟩
  have more : full.Extends t {t with log} := full.Extends.append_log valid tokens
  have h' := h.grow (tr := {tokens := [specToken marker]}) more (by simp [groups.recorded, tokens])
  have ready : Operand src s {t with log} head ctx mods key
      (first.append {tokens := [specToken marker]}) pos :=
    ⟨h'.atPos _, saved, before.trans bounds.1, lo.trans bounds.1, bounds.2, hm, resolved⟩
  rw [WP.spec_ok]
  exact step_spec ready

end seedbed_typescript.parser.driver.object_data
