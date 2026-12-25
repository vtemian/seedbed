import Proofs.TypeScript.Parser.DriverForRange
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_loop

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


variable {head : Full.ForHead} {tail : Tail} {partValue : Full.ForTail}
  {init test increment : Option full.NodeId} {check update : Option Full.Node}
  {modifier : Option text.Span} {binding : full.NodeId} {initial : Full.Node}

theorem update_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (semi : head.boundary.kind = .semicolon)
    (plain : head.awaited = none) (a : Resolved src t init head.initial)
    (b : Resolved src t test check) :
    child lead (.Update init test) ⦃ next => Goal src s lead (Initial.prependReply first
      (Initial.bindReply (Full.forOptional ctx lead.q.pos.val (read src lead))
        (fun update q => Full.forClose src.spec ctx (read src lead) head
          (.classic check update) q)))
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
    apply reject_spec h (.Update init test) post
    · intro more tokens miss
      simp only [absent, miss, Initial.optReply, Initial.bindReply_pure]
      exact close_spec (stay h more tokens) start (.classic semi plain
        (arrow.optional_grow a more.2.2.1) (arrow.optional_grow b more.2.2.1) rfl)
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
    exact close_spec ready start (.classic semi plain
      (arrow.optional_grow a more.2.2.1) (arrow.optional_grow b more.2.2.1) target)

def forAfterTest (src : Full.Read.Input) (ctx : Initial.Context) (call : Initial.Call Full.Value)
    (head : Full.ForHead) (check : Option Full.Node) (pos : Nat) : Initial.Reply Full.Node :=
  Initial.bindReply (Full.forSemi src ctx pos true) fun _ p =>
    Initial.bindReply (Full.forOptional ctx p call) fun update q =>
      Full.forClose src ctx call head (.classic check update) q

theorem semi_committed {source : Full.Read.Input} {pos : Nat} :
    Full.forSemi source ctx pos true ≠ .fail .miss := by
  simp only [Full.forSemi, ↓reduceIte]
  cases eq : Full.typeCloseRequired source ctx pos .semicolon with
  | hit => simp [Initial.markReply]
  | fail why => cases why <;> first | exact False.elim (Full.import_required_noMiss eq) | simp [Initial.markReply]

theorem second_spec [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val) (semi : head.boundary.kind = .semicolon)
    (plain : head.awaited = none) (a : Resolved src t init head.initial) (b : Resolved src t test check) :
    second src t lead init test ⦃ next out => Goal src s lead (Initial.prependReply first
      (forAfterTest src.spec ctx (read src lead) head check lead.q.pos.val)) next out ⦄ := by
  rw [second, forAfterTest]
  apply advance_spec h _ _ _ _ _ semi_committed (full.Post.tagged
    (import_token.take_spec src t lead.q.pos .Semicolon .Required ctx h.mode h.ext.2.1 trivial))
  intro u p tr more ready
  exact update_spec ready start semi plain (arrow.optional_grow a more.2.2.1)
    (arrow.optional_grow b more.2.2.1)

end seedbed_typescript.parser.driver.for_loop
