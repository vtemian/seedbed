import Spec.TypeScript.Full.MetaEval
import Spec.TypeScript.Full.AngleRun
import Spec.TypeScript.Full.TypeReplayEval

namespace Spec.TypeScript.Full

open Initial

inductive AccessSite where
  | member | left

def AccessSite.rule : AccessSite → Rule
  | .member => .member_expression
  | .left => .left_hand_side

def accessChild {α : Type} (site : AccessSite) (label : String) (pos : Nat)
    (action : α → Access) : Reply α → Reply AccessGroup
  | .fail why => .fail why
  | .hit value q first =>
    .hit (.inl ⟨action value, q⟩) q
      { first with marks := ⟨site.rule, label, pos, q⟩ :: first.marks }

def accessOptional (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match site with
  | .member => .fail .miss
  | .left =>
    match call .optional_chain ctx pos with
    | .fail why => .fail why
    | .hit chain q first =>
      .hit (.inr chain) q
        { first with marks := ⟨.left_hand_side, "optional", pos, q⟩ :: first.marks }

def accessAngles (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  choiceReply (accessChild site "instantiation" pos (fun (args : Delimited) => .instantiation args.items)
    (call .type_arguments_in_expression ctx pos)) (accessOptional ctx site call pos)

def accessBang (src : Source) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .bang ∧ t.precedingLineBreak = false then
      .hit (.inl ⟨.nonNull, t.span.stop⟩) t.span.stop
        ⟨[t], [⟨site.rule, "non_null", pos, t.span.stop⟩]⟩
    else accessAngles ctx site call pos

def accessTagged (src : Source) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  choiceReply (accessChild site "tagged" pos .tagged (call .tagged_template ctx pos))
    (accessBang src ctx site call pos)

def accessElement (src : Source) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  if ctx.flags.decorator then accessTagged src ctx site call pos
  else choiceReply (accessChild site "element" pos .element (call .element_access ctx pos))
    (accessTagged src ctx site call pos)

def accessProperty (src : Source) (ctx : Context) (site : AccessSite) (call : Call Value)
    (pos : Nat) (dot : Token) : Reply AccessGroup :=
  accessChild site "property" pos .property (prependReply {tokens := [dot]}
    (requiredPropertyReply src ctx dot.span.stop (call .property_access ctx dot.span.stop)))

def accessMember (src : Source) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .dot then accessProperty src ctx site call pos t
    else accessElement src ctx site call pos

def accessStep (src : Source) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match site with
  | .member => accessMember src ctx .member call pos
  | .left =>
    choiceReply (accessChild .left "call" pos (fun (args : Delimited) => .call args.items)
      (call .arguments ctx pos)) (accessMember src ctx .left call pos)

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool} {r : Rule}

theorem incremental_type_arguments_in_expression_fail (d : Nat)
    (angles : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    ∃ why, run (incremental extra) src d .type_arguments_in_expression ctx pos = .fail why := by
  cases d with
  | zero => exact ⟨_, rfl⟩
  | succ d => exact ⟨_, run_incremental_type_arguments_in_expression d angles off⟩

theorem eval_incremental_expressionArguments
    (angles : extra .type_arguments_in_expression = true) (off : extra .type_argument = false) :
    eval src (run (incremental extra) src d) ctx pos (expressionArguments (r := r)) =
      run (incremental extra) src d .type_arguments_in_expression ctx pos := by
  cases hp : ctx.flags.typeProbe with
  | true => exact expressionArguments_typeProbe hp
  | false =>
    rw [expressionArguments, eval_choice, eval_ref, typeArgumentDiagnostic_result]
    cases d with
    | zero => rfl
    | succ d =>
      simp only [run_incremental_type_arguments_in_expression d angles off, hp, Bool.false_eq_true,
        ↓reduceIte, angleEntry, Context.enter_mode]
      cases scan src pos .typeDelimiter ctx.mode with
      | error => rfl
      | ok left =>
        by_cases hk : left.kind = .less
        · simp only [ite_eq_left hk]
          rw [angleFailure_step (ctx := ctx)]
          simp only [angleRead, hp, Bool.false_eq_true, ↓reduceIte]
          cases d <;> rfl
        · simp only [ite_eq_right hk] <;> rfl

end Spec.TypeScript.Full
