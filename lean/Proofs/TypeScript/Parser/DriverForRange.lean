import Proofs.TypeScript.Parser.DriverForAdvance
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_loop

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


variable {head : Full.ForHead} {tail : Tail} {partValue : Full.ForTail}
  {init test increment : Option full.NodeId} {check update : Option Full.Node}
  {modifier : Option text.Span} {binding : full.NodeId} {initial : Full.Node}

theorem tagged_spec [src.Fresh] {pos : Nat} {label : String} {a : Initial.Reply Full.Node}
    {m : Result (Step × full.Parser)}
    (h : m ⦃ next out => Goal src s lead (Initial.prependReply first a) next out ⦄) :
    m ⦃ next out => Goal src s lead
      (Initial.prependReply first (Initial.markReply .for_statement label pos a)) next out ⦄ := by
  apply WP.spec_mono h
  rintro ⟨step, t⟩ done
  apply done.mono
  intro r out post
  cases a with
  | fail => exact post
  | hit v q tr =>
    obtain ⟨ext, result⟩ := post
    refine ⟨ext, ?_⟩
    cases r with
    | Err err =>
      cases err with
      | Pending => cases result.2
      | Parse e =>
        cases e
        case TooLarge => exact result
        case Miss => cases result.2
        all_goals contradiction
    | Ok x =>
      obtain ⟨_, _, _, hit, rel, tokens⟩ := result
      cases hit
      exact ⟨v, q, _, rfl, rel, by simpa using tokens⟩

private theorem keys_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (kw : head.boundary.kind = .kwIn)
    (plain : head.awaited = none) (present : head.initial = some initial)
    (base : full.Means src.spec t binding initial) :
    child lead (.Keys binding) ⦃ next => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.statementRead src.spec ctx lead.q.pos.val (read src lead))
        fun expr q => Full.forClose src.spec ctx (read src lead) head (.keys expr) q))
      next t ⦄ := by
  let request := {lead.q with context := {lead.q.context with allow_in := true}}
  have hc : request.context = full.project (ctx.enter .allowIn) := by
    simp only [request, h.context]
    rfl
  simp only [child, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t request (.Node .Expression) (ctx.enter .allowIn) rfl h.mode hc h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec lead.q.pos.val) t r u
    (read src lead .expression (ctx.enter .allowIn) lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, Full.statementRead]
  cases r with
  | Err err => exact required_spec (phase := .Keys binding) h post _ rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, rel, seen⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.move item.stop more (valid.lo.trans valid.gap) valid.bound (tr := tr) seen
    simp only [resume, unpacked, advance_eq, Std.bind_ok, hit, valid.end_eq, Full.recoverExpression,
      Initial.choiceReply, Full.import_bind_hit, Full.prependReply_append]
    exact close_spec ready start (.keys kw plain present (base.grow more.2.2.1) valid.node_rel.2.2)

theorem keysPart_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (kw : head.boundary.kind = .kwIn)
    (plain : head.awaited = none) (present : head.initial = some initial)
    (base : full.Means src.spec t binding initial)
    (seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes lead.q.pos.val .normal = .ok head.boundary) :
    advance_part src t lead (.KwIn, (.RequiredWord lead.q.context)) (.Keys binding)
      ⦃ next out => Goal src s lead (Initial.prependReply first
        (Full.forNext src.spec ctx (read src lead) head lead.q.pos.val)) next out ⦄ := by
  have eq : Full.importWord src.spec ctx lead.q.pos.val .kwIn =
      Full.Read.exportKeywordReply src.spec ctx lead.q.pos.val .kwIn true := by
    simp [Full.importWord, Full.Read.exportKeywordReply, seen, kw]
  simp only [Full.forNext, kw,
    show TokenKind.kwIn ≠ .semicolon by decide, ↓reduceIte, Full.forBranch, Full.forKeys,
    Initial.bindReply_assoc, Initial.bindReply_pure, eq]
  apply tagged_spec
  apply advance_spec h _ _ _ _ _ Full.requiredWord_committed
    (import_token.take_spec src t lead.q.pos .KwIn (.RequiredWord lead.q.context) ctx
      h.mode h.ext.2.1 h.context)
  intro u p tr more ready
  exact keys_spec ready start kw plain present (base.grow more.2.2.1)

private theorem values_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (kw : head.boundary.kind = .kwOf)
    (awaited : full.loopAwait (.ofContext ctx) modifier = head.awaited) (present : head.initial = some initial)
    (base : full.Means src.spec t binding initial) :
    child lead (.Values modifier binding) ⦃ next => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.forValue src.spec ctx lead.q.pos.val (read src lead))
        fun expr q => Full.forClose src.spec ctx (read src lead) head (.values expr) q))
      next t ⦄ := by
  let request := {lead.q with context := {lead.q.context with allow_in := true, allow_arrow_return := true}}
  have hc : request.context = full.project ((ctx.enter .allowIn).enter .freshAssignment) := by
    simp only [request, h.context]
    rfl
  simp only [child, full.Request.fresh_assignment_eq, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t request (.Node .AssignmentExpression) ((ctx.enter .allowIn).enter .freshAssignment) rfl h.mode hc h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec lead.q.pos.val) t r u
    (read src lead .assignment_expression ((ctx.enter .allowIn).enter .freshAssignment) lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, Full.forValue]
  cases r with
  | Err err => exact required_spec (phase := .Values modifier binding) h post _ rfl
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, rel, seen⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.move item.stop more (valid.lo.trans valid.gap) valid.bound (tr := tr) seen
    simp only [resume, unpacked, advance_eq, Std.bind_ok, hit, valid.end_eq, Full.recoverExpression,
      Initial.choiceReply, Full.import_bind_hit, Full.prependReply_append]
    exact close_spec ready start (.values kw awaited present (base.grow more.2.2.1) valid.node_rel.2.2)

theorem valuesPart_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (kw : head.boundary.kind = .kwOf)
    (awaited : full.loopAwait (.ofContext ctx) modifier = head.awaited) (present : head.initial = some initial)
    (base : full.Means src.spec t binding initial)
    (seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes lead.q.pos.val .normal = .ok head.boundary) :
    advance_part src t lead (.KwOf, (.RequiredWord lead.q.context)) (.Values modifier binding)
      ⦃ next out => Goal src s lead (Initial.prependReply first
        (Full.forNext src.spec ctx (read src lead) head lead.q.pos.val)) next out ⦄ := by
  have eq : Full.importWord src.spec ctx lead.q.pos.val .kwOf =
      Full.Read.exportKeywordReply src.spec ctx lead.q.pos.val .kwOf true := by
    simp [Full.importWord, Full.Read.exportKeywordReply, seen, kw]
  simp only [Full.forNext, kw, show TokenKind.kwOf ≠ .kwIn by decide,
    show TokenKind.kwOf ≠ .semicolon by decide, ↓reduceIte, Full.forBranch, Full.forValues,
    Initial.bindReply_assoc, Initial.bindReply_pure, eq]
  apply tagged_spec
  apply advance_spec h _ _ _ _ _ Full.requiredWord_committed
    (import_token.take_spec src t lead.q.pos .KwOf (.RequiredWord lead.q.context) ctx
      h.mode h.ext.2.1 h.context)
  intro u p tr more ready
  exact values_spec ready start kw awaited present (base.grow more.2.2.1)

end seedbed_typescript.parser.driver.for_loop
