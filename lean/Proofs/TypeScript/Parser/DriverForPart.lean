import Proofs.TypeScript.Parser.DriverForClassic
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.for_loop

open Spec.TypeScript branch

variable {src : reader.Input} {s t u : full.Parser} {lead : branch.Lead} {ctx : Initial.Context}
  {first : Initial.Derivation} {stmt value : Full.Node} {stmtId valueId : full.NodeId}


variable {head : Full.ForHead} {tail : Tail} {partValue : Full.ForTail}
  {init test increment : Option full.NodeId} {check update : Option Full.Node}
  {modifier : Option text.Span} {binding : full.NodeId} {initial : Full.Node}

variable {kw : Token} {aw initValue : Option Full.Node}

abbrev HeadResult (src : reader.Input) (lead : branch.Lead) (ctx : Initial.Context)
    (pos : Nat) (first : Initial.Derivation) (a : Initial.Reply Full.ForHead) :=
  Initial.bindReply (Initial.markReply .for_statement "head" pos (Initial.prependReply first a))
    (Full.forNext src.spec ctx (read src lead))

abbrev ForGoal (src : reader.Input) (s : full.Parser) (lead : branch.Lead) (ctx : Initial.Context)
    (pos : Nat) (first : Initial.Derivation) (a : Initial.Reply Full.ForHead) :=
  Goal src s lead (HeadResult src lead ctx pos first a)

def dispatchPart (src : reader.Input) (t : full.Parser) (lead : branch.Lead)
    (m : Option text.Span) (i : Option full.NodeId) (x : token.Token) : Result (Step × full.Parser) :=
  let mode := import_token.Mode.RequiredWord lead.q.context
  if m.isNone && (specToken x).kind == .semicolon then
    advance_part src t lead (.Semicolon, .Required) (.Test i)
  else
    match i with
    | some id =>
      if m.isNone && (specToken x).kind == .kwIn then
        advance_part src t lead (.KwIn, mode) (.Keys id)
      else if (specToken x).kind == .kwOf then
        advance_part src t lead (.KwOf, mode) (.Values m id)
      else ok (.Done (.Err (.Parse (.SyntaxError x.span.start))), t)
    | none => ok (.Done (.Err (.Parse (.SyntaxError x.span.start))), t)

theorem dispatch_valid [src.Fresh] (h : Ready src s t lead ctx first)
    (start : head.keyword.span.start = lead.start.val)
    (awaited : full.loopAwait (.ofContext ctx) modifier = head.awaited)
    (rel : Resolved src t init head.initial) (x : token.Token)
    (same : head.boundary = specToken x) (valid : head.valid = true)
    (seen : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes lead.q.pos.val .normal = .ok head.boundary) :
    dispatchPart src t lead modifier init x ⦃ next out => Goal src s lead (Initial.prependReply first
      (Full.forNext src.spec ctx (read src lead) head lead.q.pos.val)) next out ⦄ := by
  obtain ⟨selected, hk⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp valid).2
  have leading : head.boundary.kind ≠ .semicolon →
      ∃ id v, init = some id ∧ head.initial = some v ∧ full.Means src.spec t id v := by
    intro ne
    have present : head.initial.isSome = true := by
      simpa [ne] using (Bool.and_eq_true_iff.mp valid).1
    cases init with
    | none =>
      have eq : none = head.initial := Option.some.inj rel
      simp [← eq] at present
    | some id =>
      obtain ⟨v, hd, he⟩ := Option.map_eq_some_iff.mp rel
      exact ⟨id, v, rfl, he.symm, hd⟩
  have plain : head.awaited.isSome = false → modifier = none ∧ head.awaited = none := by
    rw [← awaited]
    cases modifier <;> simp [full.loopAwait]
  rcases Full.forKind_boundary hk with ⟨semi, _, no⟩ | ⟨key, _, no⟩ | ⟨ofWord, _⟩
  · obtain ⟨rfl, empty⟩ := plain no
    simp only [dispatchPart, ← same, semi, Option.isNone, beq_self_eq_true,
      Bool.true_and, ↓reduceIte]
    exact classic_spec h start semi empty rel seen
  · obtain ⟨rfl, empty⟩ := plain no
    obtain ⟨id, v, rfl, present, hd⟩ := leading (by rw [key]; decide)
    simp only [dispatchPart, ← same, key, Option.isNone, Bool.true_and, beq_iff_eq,
      show TokenKind.kwIn ≠ .semicolon by decide, ↓reduceIte]
    exact keysPart_spec h start key empty present hd seen
  · obtain ⟨id, v, rfl, present, hd⟩ := leading (by rw [ofWord]; decide)
    simp only [dispatchPart, ← same, ofWord, Bool.and_eq_true, beq_iff_eq,
      show TokenKind.kwOf ≠ .semicolon by decide, show TokenKind.kwOf ≠ .kwIn by decide,
      and_false, ↓reduceIte]
    exact valuesPart_spec h start ofWord awaited present hd seen

theorem dispatch_invalid (head : Full.ForHead)
    (awaited : full.loopAwait (.ofContext ctx) modifier = head.awaited)
    (rel : Resolved src t init head.initial) (x : token.Token)
    (same : head.boundary = specToken x) (invalid : head.valid = false) :
    dispatchPart src t lead modifier init x =
      ok (.Done (.Err (.Parse (.SyntaxError x.span.start))), t) := by
  have absent : init.isSome = head.initial.isSome := by
    cases init with
    | none =>
      have eq : none = head.initial := Option.some.inj rel
      rw [← eq]
      rfl
    | some id =>
      obtain ⟨v, _, he⟩ := Option.map_eq_some_iff.mp rel
      rw [← he]
      rfl
  rw [Full.ForHead.valid, same, ← awaited, ← absent] at invalid
  cases modifier <;> cases init <;> simp only [dispatchPart, Option.isNone,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
  all_goals
    repeat' first
      | rfl
      | (split; next yes => rw [yes] at invalid; cases invalid)

end seedbed_typescript.parser.driver.for_loop
