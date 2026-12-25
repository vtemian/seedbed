import Proofs.TypeScript.Parser.DriverLoopEmit
import Proofs.TypeScript.Parser.DriverParenPublish
import Proofs.TypeScript.Parser.FullTag
import Spec.TypeScript.Full.ForStatementRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_loop

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


abbrev Resolved (src : reader.Input) (t : full.Parser) (id : Option full.NodeId)
    (value : Option Full.Node) := full.resolveOptional (full.decode src.spec t.nodes.val) id =
      some value

variable {head : Full.ForHead} {tail : Tail} {partValue : Full.ForTail}
  {init test increment : Option full.NodeId} {check update : Option Full.Node}
  {modifier : Option text.Span} {binding : full.NodeId} {initial : Full.Node}

inductive Tail.Valid (src : reader.Input) (t : full.Parser) (ctx : Initial.Context)
    (head : Full.ForHead) : Tail → Full.ForTail → Prop
  | classic {i j k v w} (semi : head.boundary.kind = .semicolon) (plain : head.awaited = none)
      (a : Resolved src t i head.initial) (b : Resolved src t j v) (c : Resolved src t k w) :
      Tail.Valid src t ctx head (.Classic i j k) (.classic v w)
  | keys {i j v w} (kw : head.boundary.kind = .kwIn) (plain : head.awaited = none)
      (present : head.initial = some v) (a : full.Means src.spec t i v)
      (b : full.Means src.spec t j w) : Tail.Valid src t ctx head (.Keys i j) (.keys w)
  | values {m i j v w} (kw : head.boundary.kind = .kwOf)
      (awaited : full.loopAwait (.ofContext ctx) m = head.awaited)
      (present : head.initial = some v) (a : full.Means src.spec t i v)
      (b : full.Means src.spec t j w) :
      Tail.Valid src t ctx head (.Values m i j) (.values w)

theorem Tail.Valid.grow [src.Fresh] (valid : tail.Valid src t ctx head partValue) (more : full.Extends t u) :
    tail.Valid src u ctx head partValue := by
  have hp := more.2.2.1
  cases valid with
  | classic semi plain a b c =>
    exact .classic semi plain (arrow.optional_grow a hp) (arrow.optional_grow b hp)
      (arrow.optional_grow c hp)
  | keys kw plain present a b => exact .keys kw plain present (a.grow hp) (b.grow hp)
  | values kw aw present a b => exact .values kw aw present (a.grow hp) (b.grow hp)

theorem Tail.Valid.selected (valid : tail.Valid src t ctx head partValue) :
    Full.forKind head.awaited.isSome head.boundary.kind = some partValue.kind := by
  cases valid with
  | classic semi plain => rw [semi, plain]; rfl
  | keys kw plain => rw [kw, plain]; rfl
  | values kw => rw [kw]; rfl

theorem emit_spec [src.Fresh] (h : Ready src s t lead ctx first) (start : head.keyword.span.start = lead.start.val)
    (valid : tail.Valid src t ctx head partValue)
    (body : full.Means src.spec t stmtId stmt) (stop : stmt.span.stop = lead.q.pos.val) :
    emit t lead tail stmtId ⦃ next out => Goal src s lead
      (.hit (head.build ctx partValue stmt) lead.q.pos.val first) next out ⦄ := by
  unfold full.Means at body
  cases valid with
  | classic _ _ a b c =>
    simp only [emit, Std.bind_ok]
    apply loops.emit_spec h
    unfold Resolved at a b c
    rw [full.decodeNode, ite_eq_left ⟨h.lo, h.hi⟩]
    simp [h.context, a, b, c, body, Full.ForHead.build, start, stop]
    rfl
  | keys _ _ present a b =>
    simp only [emit, Std.bind_ok]
    apply loops.emit_spec h
    unfold full.Means at a b
    rw [full.decodeNode, ite_eq_left ⟨h.lo, h.hi⟩]
    simp [h.context, a, b, present, body, Full.ForHead.build, start, stop]
    rfl
  | values _ aw present a b =>
    simp only [emit, Std.bind_ok]
    apply loops.emit_spec h
    unfold full.Means at a b
    rw [full.decodeNode, ite_eq_left ⟨h.lo, h.hi⟩]
    simp [h.context, full.fullFlags_project, aw, a, b, present, body,
      Full.ForHead.build, start, stop]
    rfl

theorem stay (h : Ready src s t lead ctx first) (more : full.Extends t u)
    (same : u.log.entries = t.log.entries) : Ready src s u lead ctx first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.log, h.width,
    h.children, h.saved, h.ext.trans more, by rw [same, h.tokens], h.lo, h.hi⟩

theorem reject_spec [src.Fresh] {rel : full.Parser → dispatch.Value → Full.Node → Nat → Prop}
    {err : dispatch.StageError} {z : Initial.Reply Full.Node} (h : Ready src s t lead ctx first)
    (phase : Phase) (post : dispatch.StagePost rel t (.Err err) u z)
    (answer : Initial.Reply Full.Node)
    (miss : full.Extends t u → u.log.entries = t.log.entries → z = .fail .miss →
      absent src u lead phase ⦃ next out => Goal src s lead answer next out ⦄)
    (eq : ∀ why, why ≠ .miss → z = .fail why → answer = .fail why) :
    resume src u lead phase (.Err err) ⦃ next out => Goal src s lead answer next out ⦄ := by
  obtain ⟨ext, result⟩ := post
  have grow := h.ext.trans ext
  cases err with
  | Pending target =>
    simp only [resume, h.saved]
    exact pending_spec h.log grow (eq _ (by simp) result.2)
  | Parse e =>
    cases e
    case Miss => exact miss ext result.1 result.2
    all_goals
      simp only [resume, WP.spec_ok]
      apply Delivers.done
      refine ⟨grow, ?_⟩
    case TooLarge => exact result
    all_goals exact eq _ (by simp) result

end seedbed_typescript.parser.driver.for_loop
