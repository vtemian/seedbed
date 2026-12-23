import Spec.TypeScript.Full.PredicateRun

namespace Spec.TypeScript.Full

open Initial

def assertionToken (src : Source) (ctx : Context) (pos : Nat) : Option Token :=
  match scan src pos .normal ctx.mode with
  | .error _ => none
  | .ok kw =>
    if kw.kind = .kwAsserts then
      match scan src kw.span.stop .normal ctx.mode with
      | .error _ => none
      | .ok next => if !next.precedingLineBreak && propertyWord next then some kw else none
    else none

def assertionNameAllowed (ctx : Context) (kind : TokenKind) : Bool :=
  (NameRole.ordinary.accepts kind && ctx.permitsReference kind) ||
    (ctx.flags.typeProbe && kind == .privateIdentifier)

def assertionNameReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if assertionNameAllowed ctx t.kind then
      choiceReply (run grammar src d .identifier_reference ctx pos)
        (run grammar src d .private_name ctx pos)
    else .fail (.syntaxError t.span.start)

def predicateAssertion (src : Source) (ctx : Context) (pos d : Nat) (ty : Nat → Reply Node) :=
  match assertionToken src ctx pos with
  | none => Reply.fail .miss
  | some t =>
    if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
      .fail (.syntaxError t.span.start)
    else predicateAfterSubject src ctx pos ty (some t)
      (predicateSubject (run grammar src d .this_type ctx t.span.stop)
        (assertionNameReply src ctx t.span.stop d))

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem assertionToken_some {kw : Token} (hit : assertionToken src ctx pos = some kw) :
    scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = .kwAsserts := by
  unfold assertionToken at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hk =>
      split at hit
      · contradiction
      split at hit
      · cases hit; exact ⟨hs, hk⟩
      · contradiction
    · contradiction

private theorem eval_assertsAhead :
    eval src call ctx pos (assertsAhead (r := .asserts_predicate)) =
      if (assertionToken src ctx pos).isSome then .hit () pos {} else .fail .miss := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [assertsAhead, eval, tok, hs, assertionToken, Failure.speculate]
  | ok t =>
    by_cases hk : t.kind = .kwAsserts
    case neg => simp [assertsAhead, eval, tok, hs, hk, assertionToken, Failure.speculate]
    cases hn : scan src t.span.stop .normal ctx.mode with
    | error => simp [assertsAhead, eval, tok, hs, hk, hn, assertionToken, Failure.speculate]
    | ok u =>
      cases hb : u.precedingLineBreak <;> cases hw : propertyWord u <;>
        simp [assertsAhead, eval, tok, hs, hk, hn, hb, hw, assertionToken, Failure.speculate]

private theorem eval_assertsName :
    eval src (run (incremental extra) src d) ctx pos assertsName =
      assertionNameReply src ctx pos d := by
  rw [assertsName, eval, eval, eval, eval, assertionNameReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    unfold assertionNameAllowed
    by_cases allowed : ((NameRole.ordinary.accepts t.kind && ctx.permitsReference t.kind) ||
        (ctx.flags.typeProbe && t.kind == .privateIdentifier)) = true
    · simp only [ite_eq_left allowed, eval_choice, eval_ref,
        predicate_leaf (r := .identifier_reference) rfl, predicate_leaf (r := .private_name) rfl]
      cases choiceReply (run grammar src d .identifier_reference ctx pos)
        (run grammar src d .private_name ctx pos) <;> simp [Derivation.append]
    · simp only [ite_eq_right allowed]

private def assertionLead (pos : Nat) (kw : Token) : Reply (String × Node) → Reply (Token × Node)
  | .fail why => .fail why
  | .hit (label, v) stop tr => .hit (kw, v) stop
      ⟨kw :: tr.tokens, ⟨.asserts_predicate, label, pos, stop⟩ :: tr.marks⟩

private theorem eval_assertionHead (label : Alternative .asserts_predicate)
    (on : enabled .asserts_predicate label ctx = true)
    (parser : Body .asserts_predicate Node) :
    eval src call ctx pos (assertionHead label parser) =
      match assertionToken src ctx pos with
      | none => .fail .miss
      | some kw =>
        if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
          .fail (.syntaxError kw.span.start)
        else assertionLead pos kw (predicateLabel label.val (eval src call ctx kw.span.stop parser)) := by
  rw [assertionHead, eval_tag, ite_eq_left on, eval, eval, eval_assertsAhead]
  cases ha : assertionToken src ctx pos with
  | none => rfl
  | some kw =>
    obtain ⟨hs, hk⟩ := assertionToken_some ha
    simp only [Option.isSome_some, ↓reduceIte, eval_seq, eval_typeKeyword .kwAsserts (by decide), hs, hk]
    by_cases he : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
    · simp [he, bindReply, markReply]
    simp only [ite_eq_right he, bindReply]
    cases eval src call ctx kw.span.stop parser <;>
      simp [bindReply, markReply, predicateLabel, assertionLead, Derivation.append]

private def assertionHeads : Body .asserts_predicate (Token × Node) :=
  .choice (assertionHead ⟨"this", by decide⟩ (.ref .this_type))
    (assertionHead ⟨"name", by decide⟩ assertsName)

private theorem eval_assertionHeads :
    eval src (run (incremental extra) src d) ctx pos assertionHeads =
      match assertionToken src ctx pos with
      | none => .fail .miss
      | some kw =>
        if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
          .fail (.syntaxError kw.span.start)
        else assertionLead pos kw (predicateSubject
          (run grammar src d .this_type ctx kw.span.stop)
          (assertionNameReply src ctx kw.span.stop d)) := by
  rw [assertionHeads, eval_choice, eval_assertionHead ⟨"this", by decide⟩ (by rfl),
    eval_assertionHead ⟨"name", by decide⟩ (by rfl)]
  cases assertionToken src ctx pos with
  | none => rfl
  | some kw =>
    simp only [eval_ref, predicate_leaf (r := .this_type) rfl, eval_assertsName, predicateSubject]
    by_cases he : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
    · simp [he, choiceReply]
    simp only [ite_eq_right he]
    cases run grammar src d .this_type ctx kw.span.stop with
    | fail why => cases why <;> rfl
    | hit => rfl

theorem run_incremental_asserts_predicate (d : Nat) (on : extra .asserts_predicate = true) :
    run (incremental extra) src (d + 1) .asserts_predicate ctx pos =
      predicateAssertion src ctx pos d (run (incremental extra) src d .type ctx) := by
  rw [run, incremental_step (body := assertsPredicate) on rfl]
  let build := fun (ctx : Context) (a : (Token × Node) × Option Node) =>
    Node.predicate ctx (some (Node.inContext ctx a.1.1.span .assertsKeyword .nil)) a.1.2 a.2
  change eval src (run (incremental extra) src d) ctx pos
    (.mapWithContext build (.seq assertionHeads (opt assertionType))) = _
  rw [eval_mapWithContext, eval, eval_assertionHeads, predicateAssertion]
  cases assertionToken src ctx pos with
  | none => rfl
  | some kw =>
    by_cases he : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
    · simp only [ite_eq_left he]
    simp only [ite_eq_right he]
    cases predicateSubject (run grammar src d .this_type ctx kw.span.stop)
      (assertionNameReply src ctx kw.span.stop d) with
    | fail => rfl
    | hit pair q first =>
      obtain ⟨label, v⟩ := pair
      simp only [assertionLead, predicateAfterSubject, predicateTail, eval_opt, assertionType,
        eval_tag, ite_eq_left (show enabled .asserts_predicate ⟨"is", by decide⟩ ctx = true by rfl),
        eval_map, eval_seq, eval_typeKeyword .kwIs (by decide)]
      cases hs : scan src q .normal ctx.mode with
      | error => rfl
      | ok t =>
        by_cases hk : t.kind = .kwIs
        case neg =>
          simp [hk, bindReply, optReply, markReply, predicateBare, PredicateHead.prefix,
            PredicateHead.mod, Derivation.append, build]
        by_cases escaped : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) = true
        · simp [hk, escaped, bindReply, optReply, markReply]
        simp only [hk, ite_eq_right escaped, ↓reduceIte, bindReply, eval_cut, eval_predicateTarget,
          predicateFinish]
        cases typeOperandReply src ctx t.span.stop
            (run (incremental extra) src d .type ctx t.span.stop) with
        | fail why =>
          cases why <;> simp [cutReply, bindReply, optReply, markReply]
        | hit =>
          simp [cutReply, bindReply, optReply, markReply, prependReply, PredicateHead.prefix,
            PredicateHead.mod, Derivation.append, build]

end Spec.TypeScript.Full
