import Spec.TypeScript.Full.AccessStepRun

namespace Spec.TypeScript.Full

open Initial

def liftGroup {α : Type} (view : α → AccessGroup) : Reply α → Reply AccessGroup
  | .fail why => .fail why
  | .hit value q first => .hit (view value) q first

private def actionGroup : Reply Access → Reply AccessGroup
  | .fail why => .fail why
  | .hit value q first => .hit (.inl ⟨value, q⟩) q first

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}
  {r : Rule}

private theorem eval_taken (action : Body r Access) :
    liftGroup Sum.inl (eval src call ctx pos (takenSuffix action)) =
      actionGroup (eval src call ctx pos action) := by
  rw [takenSuffix, eval, eval]
  cases eval src call ctx pos action with
  | fail => rfl
  | hit => simp [eval_here, liftGroup, actionGroup, Derivation.append]

private theorem choose_action (a b : Reply Access) (rest : Reply AccessGroup) :
    choiceReply (actionGroup (choiceReply a b)) rest =
      choiceReply (actionGroup a) (choiceReply (actionGroup b) rest) := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

private def AccessSite.propLabel (s : AccessSite) : Alternative s.rule :=
  ⟨"property", by cases s <;> decide⟩

private def AccessSite.elemLabel (s : AccessSite) : Alternative s.rule :=
  ⟨"element", by cases s <;> decide⟩

private def AccessSite.tagLabel (s : AccessSite) : Alternative s.rule :=
  ⟨"tagged", by cases s <;> decide⟩

private def AccessSite.bangLabel (s : AccessSite) : Alternative s.rule :=
  ⟨"non_null", by cases s <;> decide⟩

private def AccessSite.instLabel (s : AccessSite) : Alternative s.rule :=
  ⟨"instantiation", by cases s <;> decide⟩

private def accessActions (s : AccessSite) : Body s.rule Access :=
  .choice (memberSuffix s.propLabel s.elemLabel s.tagLabel s.bangLabel)
    (instantiationSuffix s.instLabel (match s with | .member => false | .left => true))

private theorem prop_choice (s : AccessSite) :
    choiceReply (actionGroup (eval src call ctx pos (propertySuffix s.propLabel)))
      (accessElement src ctx s call pos) = accessMember src ctx s call pos := by
  have on : enabled s.rule s.propLabel ctx = true := by cases s <;> rfl
  rw [propertySuffix, eval_tag, ite_eq_left on, eval, eval, tok, eval, accessMember]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .dot
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, eval_requiredProperty,
        eval_ref, accessProperty]
      have keep := requiredProperty_committed (src := src) (ctx := ctx) (pos := t.span.stop)
        (call .property_access ctx t.span.stop)
      cases h : requiredPropertyReply src ctx t.span.stop (call .property_access ctx t.span.stop) with
      | hit => rfl
      | fail why => cases why <;> first | rfl | exact False.elim (keep h)
    · simp [hk, markReply, actionGroup, choiceReply]

private theorem elem_choice (s : AccessSite) :
    choiceReply (actionGroup (eval src call ctx pos (elementSuffix s.elemLabel)))
      (accessTagged src ctx s call pos) = accessElement src ctx s call pos := by
  have on : enabled s.rule s.elemLabel ctx = true := by cases s <;> rfl
  rw [elementSuffix, eval_tag, ite_eq_left on, eval, eval, eval, eval, accessElement]
  dsimp only
  cases ctx.flags.decorator with
  | true => rfl
  | false =>
    simp only [eval_ref, Bool.not_false, ↓reduceIte]
    cases call .element_access ctx pos <;> rfl

private theorem tag_choice (s : AccessSite) :
    choiceReply (actionGroup (eval src call ctx pos (taggedSuffix s.tagLabel)))
      (accessBang src ctx s call pos) = accessTagged src ctx s call pos := by
  have on : enabled s.rule s.tagLabel ctx = true := by cases s <;> rfl
  rw [taggedSuffix, eval_tag, ite_eq_left on, eval, eval_ref, accessTagged]
  cases call .tagged_template ctx pos <;> rfl

private theorem bang_choice (s : AccessSite) :
    choiceReply (actionGroup (eval src call ctx pos (nonNullSuffix s.bangLabel)))
      (accessAngles ctx s call pos) = accessBang src ctx s call pos := by
  have on : enabled s.rule s.bangLabel ctx = true := by cases s <;> rfl
  rw [nonNullSuffix, eval_tag, ite_eq_left on, eval, postfixToken, eval, tok, eval, accessBang]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .bang
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he)]
      cases t.precedingLineBreak <;> simp [hk, markReply, actionGroup, choiceReply,
        AccessSite.bangLabel]
    · simp [hk, markReply, actionGroup, choiceReply]

private theorem angle_choice (s : AccessSite) (optional : Bool)
    (angles : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    choiceReply (actionGroup (eval src (run (incremental extra) src d) ctx pos
      (instantiationSuffix s.instLabel optional)))
      (accessOptional ctx s (run (incremental extra) src d) pos) =
      accessAngles ctx s (run (incremental extra) src d) pos := by
  have on : enabled s.rule s.instLabel ctx = true := by cases s <;> rfl
  rw [instantiationSuffix, eval_tag, ite_eq_left on, eval, eval, eval,
    eval_incremental_expressionArguments angles off, accessAngles]
  obtain ⟨why, blocked⟩ := incremental_type_arguments_in_expression_fail
    (src := src) (ctx := ctx) (pos := pos) d angles off
  rw [blocked]
  rfl

private theorem eval_actions (s : AccessSite)
    (angles : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    choiceReply (actionGroup (eval src (run (incremental extra) src d) ctx pos (accessActions s)))
      (accessOptional ctx s (run (incremental extra) src d) pos) =
      accessMember src ctx s (run (incremental extra) src d) pos := by
  unfold accessActions
  rw [eval_choice, choose_action, angle_choice s _ angles off,
    memberSuffix, eval_choice, choose_action, eval_choice, choose_action, eval_choice,
    choose_action, bang_choice, tag_choice, elem_choice, prop_choice]

private theorem action_end (a : Reply AccessGroup) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem eval_constructorSuffix
    (angles : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    liftGroup Sum.inl (eval src (run (incremental extra) src d) ctx pos constructorSuffix) =
      accessStep src ctx .member (run (incremental extra) src d) pos := by
  change liftGroup Sum.inl (eval src (run (incremental extra) src d) ctx pos
    (takenSuffix (accessActions .member))) =
      accessMember src ctx .member (run (incremental extra) src d) pos
  rw [eval_taken, ← eval_actions .member angles off]
  exact (action_end _).symm

private theorem eval_left_group :
    eval src call ctx pos accessGroup =
      choiceReply (liftGroup Sum.inl (eval src call ctx pos accessSuffix))
        (accessOptional ctx .left call pos) := by
  rw [accessGroup, eval_choice, eval, eval_tag, ite_eq_left (by rfl), eval, eval_ref, accessOptional]
  cases eval src call ctx pos accessSuffix <;> cases call .optional_chain ctx pos <;> rfl

private theorem call_eq :
    actionGroup (eval src call ctx pos (.map (fun (args : Delimited) => .call args.items) callSuffix)) =
      accessChild .left "call" pos (fun (args : Delimited) => .call args.items)
        (call .arguments ctx pos) := by
  rw [eval, callSuffix, eval_tag, ite_eq_left (by rfl), eval_ref]
  cases call .arguments ctx pos <;> rfl

theorem eval_accessGroup
    (angles : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    eval src (run (incremental extra) src d) ctx pos accessGroup =
      accessStep src ctx .left (run (incremental extra) src d) pos := by
  rw [eval_left_group, accessSuffix, eval_taken, eval_choice, choose_action, call_eq,
    accessStep, ← eval_actions .left angles off]
  rfl

end Spec.TypeScript.Full
