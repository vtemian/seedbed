import Spec.TypeScript.Full.AccessFollowRun
import Spec.TypeScript.Full.Rules.Chain
import Spec.TypeScript.Full.MetaEval

namespace Spec.TypeScript.Full

open Initial

def optionalMap {α : Type} (f : α → Access) : Reply α → Reply Access
  | .fail why => .fail why
  | .hit x q tr => .hit (f x) q tr

def optionalDiagnostic (ctx : Context) (call : Call Value) (pos : Nat) : Failure :=
  if ctx.flags.typeProbe then .miss else
    match call .type_arguments_in_expression (ctx.enter .typeProbe) pos with
    | .fail reason => reason.speculate
    | .hit .. =>
      match call .type_arguments ctx pos with
      | .fail reason => reason
      | .hit .. => .miss

def optionalAngles (ctx : Context) (call : Call Value) (pos : Nat) : Reply Delimited :=
  choiceReply (call .type_arguments_in_expression ctx pos)
    (.fail (optionalDiagnostic ctx call pos))

def optionalArgs (src : Source) (ctx : Context) (call : Call Value) (pos : Nat) (required : Bool) :
    Reply Delimited :=
  if required then
    match scan src pos .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t => if t.kind = .leftParen then cutReply pos (call .arguments ctx pos)
      else .fail (.syntaxError t.span.start)
  else call .arguments ctx pos

def optionalGeneric (src : Source) (ctx : Context) (call : Call Value) (pos : Nat)
    (tag required : Bool) : Reply Access :=
  bindReply (optionalAngles ctx call pos) fun types q =>
    if tag then optionalMap (.genericTagged types.items) (call .tagged_template ctx q)
    else optionalMap (fun args : Delimited => .genericCall types.items args.items)
      (optionalArgs src ctx call q required)

def optionalName (src : Source) (ctx : Context) (call : Call Value) (pos : Nat) (first : Bool) :
    Reply Access :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if (if first then propertyWord t else propertyWord t || t.kind == .eof) then
      match cutReply pos (call .property_access ctx pos) with
      | .fail why => .fail why
      | .hit n stop tr => if n.kind = .privateIdentifier then .fail (.syntaxError pos)
        else .hit (.property n) stop tr
    else .fail (.syntaxError t.span.start)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}

theorem eval_optionalAngles :
    eval src call ctx pos (expressionArguments (r := r)) = optionalAngles ctx call pos := by
  rw [expressionArguments, eval_choice, eval_ref, typeArgumentDiagnostic_result]
  rfl

theorem eval_optionalMap {α : Type} (f : α → Access) (a : Body r α) :
    eval src call ctx pos (.map f a) = optionalMap f (eval src call ctx pos a) := by
  rw [eval]
  cases eval src call ctx pos a <;> rfl

theorem eval_genericTag :
    eval src call ctx pos (genericTag (r := r)) =
      optionalGeneric src ctx call pos true false := by
  rw [genericTag, eval, eval, eval_optionalAngles, optionalGeneric]
  cases optionalAngles ctx call pos with
  | fail => rfl
  | hit types q =>
    dsimp only
    rw [eval_ref]
    simp only [bindReply, ↓reduceIte]
    cases call .tagged_template ctx q <;> rfl

private theorem requiredArgs :
    eval src call ctx pos (owner := r) (.map Prod.snd (.seq (.validate (fun _ t =>
        if t.kind == .leftParen then none else some t.span.start) (.peek .normal))
        (.cut (.ref .arguments)))) = optionalArgs src ctx call pos true := by
  rw [eval, eval, eval, eval, optionalArgs]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .leftParen
    · simp [hk, eval_cut, eval_ref, Derivation.append]
      cases cutReply pos (call .arguments ctx pos) <;> simp
    · simp [hk]

theorem eval_genericCall (required : Bool) :
    eval src call ctx pos (genericCall (r := r) required) =
      optionalGeneric src ctx call pos false required := by
  rw [genericCall, eval, eval, eval_optionalAngles, optionalGeneric]
  cases optionalAngles ctx call pos with
  | fail => rfl
  | hit types q =>
    cases required with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, eval_ref, optionalArgs, bindReply]
      cases call .arguments ctx q <;> rfl
    | true =>
      simp only [↓reduceIte]
      erw [requiredArgs]
      simp only [bindReply, Bool.false_eq_true, ↓reduceIte]
      cases optionalArgs src ctx call q true <;> rfl

theorem eval_optionalName (first : Bool) :
    eval src call ctx pos (chainProperty (r := r) first) =
      optionalName src ctx call pos first := by
  cases hs : scan src pos .normal ctx.mode with
  | error => cases first <;> simp [chainProperty, requiredProperty, eval, optionalName, hs]
  | ok t =>
    cases first
    · by_cases ok : propertyWord t = true ∨ t.kind = .eof
      · simp [chainProperty, requiredProperty, eval, optionalName, hs, ok, Derivation.append]
        cases call .property_access ctx pos with
        | fail why => cases why <;> rfl
        | hit n => by_cases hp : n.kind = .privateIdentifier <;> simp [hp, cutReply]
      · simp [chainProperty, requiredProperty, eval, optionalName, hs, ok]
    · by_cases ok : propertyWord t = true
      · simp [chainProperty, eval, optionalName, hs, ok, Derivation.append]
        cases call .property_access ctx pos with
        | fail why => cases why <;> rfl
        | hit n => by_cases hp : n.kind = .privateIdentifier <;> simp [hp, cutReply]
      · simp [chainProperty, eval, optionalName, hs, ok]

end Spec.TypeScript.Full
