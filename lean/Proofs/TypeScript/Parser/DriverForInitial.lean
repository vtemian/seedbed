import Proofs.TypeScript.Parser.DriverForPart
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_loop

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


variable {head : Full.ForHead} {tail : Tail} {partValue : Full.ForTail}
  {init test increment : Option full.NodeId} {check update : Option Full.Node}
  {modifier : Option text.Span} {binding : full.NodeId} {initial : Full.Node}

variable {kw : Token} {aw initValue : Option Full.Node}

private theorem scanned_part [src.Fresh] (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val) (awaited : full.loopAwait (.ofContext ctx) modifier = aw)
    (rel : Resolved src t init initValue) (x : token.Token)
    (seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes lead.q.pos.val .normal = .ok (specToken x)) :
    dispatchPart src t lead modifier init x ⦃ next out => ForGoal src s lead ctx pos first
      (Full.forBoundary src.spec ctx kw aw initValue lead.q.pos.val) next out ⦄ := by
  let head : Full.ForHead := ⟨kw, aw, initValue, specToken x⟩
  rw [Full.forBoundary, seen]
  change dispatchPart src t lead modifier init x ⦃ next out => ForGoal src s lead ctx pos first
    (if head.valid then .hit head lead.q.pos.val {} else .fail (.syntaxError x.span.start.val))
    next out ⦄
  cases valid : head.valid with
  | false =>
    rw [dispatch_invalid head awaited rel x rfl valid, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | true =>
    let tr : Initial.Derivation := ⟨(first.append {}).tokens,
      ⟨.for_statement, "head", pos, lead.q.pos.val⟩ :: (first.append {}).marks⟩
    have ready : Ready src s t lead ctx tr :=
      ⟨h.mode, h.context, h.log, h.width, h.children, h.saved, h.ext,
        by simp [tr, h.tokens, Initial.Derivation.append], h.lo, h.hi⟩
    change dispatchPart src t lead modifier init x ⦃ next out => Goal src s lead
      (Initial.bindReply (.hit head lead.q.pos.val tr)
        (Full.forNext src.spec ctx (read src lead))) next out ⦄
    rw [Full.import_bind_hit]
    exact dispatch_valid ready start awaited rel x rfl valid seen

theorem part_spec [src.Fresh] (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val) (awaited : full.loopAwait (.ofContext ctx) modifier = aw)
    (rel : Resolved src t init initValue) :
    part src t lead modifier init ⦃ next out => ForGoal src s lead ctx pos first
      (Full.forBoundary src.spec ctx kw aw initValue lead.q.pos.val) next out ⦄ := by
  rw [part]
  apply WP.spec_bind (reader.scan_doc_spec src lead.q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  cases item with
  | Err err =>
    simp only [failed, Std.bind_ok, WP.spec_ok, Full.forBoundary, ← hs, specScan]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    have go := scanned_part pos h start awaited rel x hs.symm
    cases modifier <;> cases init <;>
      simpa only [dispatchPart, kind_eq, core.option.Option.is_none, Option.isNone, Std.bind_ok,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, decide_eq_true_eq, beq_iff_eq,
        ↓reduceIte, failed, show (specToken x).kind = specTokenKind x.kind by rfl,
        show specTokenKind .Semicolon = .semicolon by rfl,
        show specTokenKind .KwOf = .kwOf by rfl, show specTokenKind .KwIn = .kwIn by rfl] using go

theorem initial_spec [src.Fresh] (pos : Nat) (h : Ready src s t lead ctx first)
    (start : kw.span.start = lead.start.val) (awaited : full.loopAwait (.ofContext ctx) modifier = aw) :
    child lead (.Initial modifier) ⦃ next => ForGoal src s lead ctx pos first
      (Full.forInitial src.spec ctx (read src lead) kw aw lead.q.pos.val) next t ⦄ := by
  simp only [child, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .ForInit) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec lead.q.pos.val) t r u
    (read src lead .for_init ctx lead.q.pos.val) at post
  simp only [driver.resume, resume_statement, Full.forInitial]
  cases r with
  | Err err =>
    apply reject_spec h (.Initial modifier) post
    · intro more tokens miss
      simp only [absent, miss, Initial.optReply, Initial.bindReply_pure]
      exact part_spec pos (stay h more tokens) start awaited rfl
    intro why ne fail
    rw [fail]
    cases why <;> first | rfl | exact False.elim (ne rfl)
  | Ok x =>
    obtain ⟨more, v, _, tr, hit, rel, seen⟩ := post
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec rel (Full.Read.run_hit_le hit)
    have ready := h.move item.stop more (valid.lo.trans valid.gap) valid.bound (tr := tr) seen
    have target : Resolved src u (some item.node.id) (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, valid.node_rel.2.2, rfl⟩
    simp only [HeadResult, resume, unpacked, advance_eq, Std.bind_ok, hit, valid.end_eq,
      Initial.optReply, Full.import_bind_hit, Full.prependReply_append]
    exact part_spec pos ready start awaited target

end seedbed_typescript.parser.driver.for_loop
