import Proofs.TypeScript.Parser.DriverForUpdate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_loop

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


variable {head : Full.ForHead} {tail : Tail} {partValue : Full.ForTail}
  {init test increment : Option full.NodeId} {check update : Option Full.Node}
  {modifier : Option text.Span} {binding : full.NodeId} {initial : Full.Node}

theorem test_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (semi : head.boundary.kind = .semicolon)
    (plain : head.awaited = none) (a : Resolved src t init head.initial) :
    child lead (.Test init) ⦃ next => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.forOptional ctx lead.q.pos.val (read src lead))
        (forAfterTest src.spec ctx (read src lead) head)))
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
  simp only [driver.resume, resume_statement, Full.forOptional]
  cases r with
  | Err err =>
    apply reject_spec h (.Test init) post
    · intro more tokens miss
      simp only [absent, miss, Initial.optReply, Initial.bindReply_pure]
      exact second_spec (stay h more tokens) start semi plain
        (arrow.optional_grow a more.2.2.1) rfl
    intro why ne fail
    rw [fail]
    cases why <;> first | rfl | exact False.elim (ne rfl)
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, rel, seen⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.move item.stop more (valid.lo.trans valid.gap) valid.bound (tr := tr) seen
    have target : Resolved src u (some item.node.id) (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, valid.node_rel.2.2, rfl⟩
    simp only [resume, unpacked, advance_eq, Std.bind_ok, hit, valid.end_eq, Initial.optReply,
      Full.import_bind_hit, Full.prependReply_append]
    exact second_spec ready start semi plain (arrow.optional_grow a more.2.2.1) target

theorem classic_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (semi : head.boundary.kind = .semicolon)
    (plain : head.awaited = none) (a : Resolved src t init head.initial)
    (seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes lead.q.pos.val .normal = .ok head.boundary) :
    advance_part src t lead (.Semicolon, .Required) (.Test init)
      ⦃ next out => Goal src s lead (Initial.prependReply first
        (Full.forNext src.spec ctx (read src lead) head lead.q.pos.val)) next out ⦄ := by
  have eq : Full.forSemi src.spec ctx lead.q.pos.val false =
      Full.forSemi src.spec ctx lead.q.pos.val true := by
    simp [Full.forSemi, Full.importToken, Full.typeCloseRequired, seen, semi]
  simp only [Full.forNext, semi, ↓reduceIte, Full.forBranch, Full.forClassic, eq,
    Initial.bindReply_assoc, Initial.bindReply_pure]
  apply tagged_spec
  apply advance_spec h _ _ _ _ _ semi_committed (full.Post.tagged
    (import_token.take_spec src t lead.q.pos .Semicolon .Required ctx h.mode h.ext.2.1 trivial))
  intro u p tr more ready
  exact test_spec ready start semi plain (arrow.optional_grow a more.2.2.1)

end seedbed_typescript.parser.driver.for_loop
