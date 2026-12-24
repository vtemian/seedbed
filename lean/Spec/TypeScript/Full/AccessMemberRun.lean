import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadMeta
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AccessStepRun

namespace Spec.TypeScript.Full

open Initial

def liftGroup {α : Type} (view : α → AccessGroup) : Reply α → Reply AccessGroup
  | .fail why => .fail why
  | .hit value q first => .hit (view value) q first

private def actionGroup : Reply Access → Reply AccessGroup
  | .fail why => .fail why
  | .hit value q first => .hit (.inl ⟨value, q⟩) q first

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
  {r : Rule}

private theorem eval_taken (action : Body r Access) :
    liftGroup Sum.inl (Doc.eval src.entry src.bytes call ctx pos (takenSuffix action)) =
      actionGroup (Doc.eval src.entry src.bytes call ctx pos action) := by
  rw [takenSuffix, Doc.eval, Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos action with
  | fail => rfl
  | hit => simp [Doc.eval_here, liftGroup, actionGroup, Derivation.append]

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
    (instantiationSuffix s.instLabel s.optional)

private theorem prop_choice (s : AccessSite) :
    choiceReply (actionGroup (Doc.eval src.entry src.bytes call ctx pos (propertySuffix s.propLabel)))
      (accessElement src ctx s call pos) = accessMember src ctx s call pos := by
  have on : enabled s.rule s.propLabel ctx = true := by cases s <;> rfl
  rw [propertySuffix, Doc.eval_tag, ite_eq_left on, Doc.eval, Doc.eval, tok, Doc.eval, accessMember]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .dot
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, Read.eval_requiredProperty (src := src),
        Doc.eval_ref, accessProperty]
      have keep := Read.requiredProperty_committed (src := src) (ctx := ctx) (pos := t.span.stop)
        (call .property_access ctx t.span.stop)
      cases h : Read.requiredPropertyReply src ctx t.span.stop (call .property_access ctx t.span.stop) with
      | hit => rfl
      | fail why => cases why <;> first | rfl | exact False.elim (keep h)
    · simp [hk, markReply, actionGroup, choiceReply]

private theorem elem_choice (s : AccessSite) :
    choiceReply (actionGroup (Doc.eval src.entry src.bytes call ctx pos (elementSuffix s.elemLabel)))
      (accessTagged src ctx s call pos) = accessElement src ctx s call pos := by
  have on : enabled s.rule s.elemLabel ctx = true := by cases s <;> rfl
  rw [elementSuffix, Doc.eval_tag, ite_eq_left on, Doc.eval, Doc.eval, Doc.eval, Doc.eval, accessElement]
  dsimp only
  cases ctx.flags.decorator with
  | true => rfl
  | false =>
    simp only [Doc.eval_ref, Bool.not_false, ↓reduceIte]
    cases call .element_access ctx pos <;> rfl

private theorem tag_choice (s : AccessSite) :
    choiceReply (actionGroup (Doc.eval src.entry src.bytes call ctx pos (taggedSuffix s.tagLabel)))
      (accessBang src ctx s call pos) = accessTagged src ctx s call pos := by
  have on : enabled s.rule s.tagLabel ctx = true := by cases s <;> rfl
  rw [taggedSuffix, Doc.eval_tag, ite_eq_left on, Doc.eval, Doc.eval_ref, accessTagged]
  cases call .tagged_template ctx pos <;> rfl

private theorem bang_choice (s : AccessSite) :
    choiceReply (actionGroup (Doc.eval src.entry src.bytes call ctx pos (nonNullSuffix s.bangLabel)))
      (accessAngles src ctx s call pos) = accessBang src ctx s call pos := by
  have on : enabled s.rule s.bangLabel ctx = true := by cases s <;> rfl
  rw [nonNullSuffix, Doc.eval_tag, ite_eq_left on, Doc.eval, postfixToken, Doc.eval, tok, Doc.eval, accessBang]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .bang
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he)]
      cases t.precedingLineBreak <;> simp [hk, markReply, actionGroup, choiceReply,
        AccessSite.bangLabel]
    · simp [hk, markReply, actionGroup, choiceReply]

private theorem angle_choice (s : AccessSite) :
    choiceReply (actionGroup (Doc.eval src.entry src.bytes call ctx pos (instantiationSuffix s.instLabel s.optional)))
      (accessOptional ctx s call pos) =
      accessAngles src ctx s call pos := by
  have on : enabled s.rule s.instLabel ctx = true := by cases s <;> rfl
  rw [instantiationSuffix, Doc.eval_tag, ite_eq_left on, Doc.eval, Doc.eval, Doc.eval,
    expressionArguments, Doc.eval_choice, Doc.eval_ref, typeArgumentDiagnostic_result, accessAngles]
  cases call .type_arguments_in_expression ctx pos with
  | fail why =>
    cases why
    case miss =>
      rw [accessPreview]
      cases ctx.flags.typeProbe with
      | true => rfl
      | false =>
        cases call .type_arguments_in_expression (ctx.enter .typeProbe) pos with
        | fail why => cases why <;> rfl
        | hit =>
          unfold accessStrict
          cases call .type_arguments ctx pos with
          | hit => rfl
          | fail why => cases why <;> rfl
    all_goals rfl
  | hit args q tr =>
    simp only [choiceReply, Doc.eval_opt, eval_instantiationCheck (src := src), accessInstantiation]
    cases instantiationCheck src ctx call s.optional q with
    | ok => rfl
    | error why =>
      cases why <;> simp [rebaseCheck, optReply, markReply, actionGroup,
        Derivation.append, AccessSite.instLabel]

private theorem eval_actions (s : AccessSite) :
    choiceReply (actionGroup (Doc.eval src.entry src.bytes call ctx pos (accessActions s)))
      (accessOptional ctx s call pos) =
      accessMember src ctx s call pos := by
  unfold accessActions
  rw [Doc.eval_choice, choose_action, angle_choice s,
    memberSuffix, Doc.eval_choice, choose_action, Doc.eval_choice, choose_action, Doc.eval_choice,
    choose_action, bang_choice, tag_choice, elem_choice, prop_choice]

private theorem action_end (a : Reply AccessGroup) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem eval_constructorSuffix :
    liftGroup Sum.inl (Doc.eval src.entry src.bytes call ctx pos constructorSuffix) =
      accessStep src ctx .member call pos := by
  change liftGroup Sum.inl (Doc.eval src.entry src.bytes call ctx pos
    (takenSuffix (accessActions .member))) =
      accessMember src ctx .member call pos
  rw [eval_taken (src := src), ← eval_actions (src := src) .member]
  exact (action_end _).symm

private theorem eval_left_group :
    Doc.eval src.entry src.bytes call ctx pos accessGroup =
      choiceReply (liftGroup Sum.inl (Doc.eval src.entry src.bytes call ctx pos accessSuffix))
        (accessOptional ctx .left call pos) := by
  rw [accessGroup, Doc.eval_choice, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval_ref, accessOptional]
  cases Doc.eval src.entry src.bytes call ctx pos accessSuffix <;> cases call .optional_chain ctx pos <;> rfl

private theorem call_eq :
    actionGroup (Doc.eval src.entry src.bytes call ctx pos (.map (fun (args : Delimited) => .call args.items) callSuffix)) =
      accessChild .left "call" pos (fun (args : Delimited) => .call args.items)
        (call .arguments ctx pos) := by
  rw [Doc.eval, callSuffix, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  cases call .arguments ctx pos <;> rfl

theorem eval_accessGroup :
    Doc.eval src.entry src.bytes call ctx pos accessGroup =
      accessStep src ctx .left call pos := by
  rw [eval_left_group (src := src), accessSuffix, eval_taken (src := src), Doc.eval_choice, choose_action, call_eq,
    accessStep, ← eval_actions (src := src) .left]
  rfl

end Spec.TypeScript.Full
