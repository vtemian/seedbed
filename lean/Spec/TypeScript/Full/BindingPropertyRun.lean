import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.BindingElementRun
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial

def propertyColon (src : Read.Input) (mode : Mode) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error d => .fail (.lexical d)
  | .ok t =>
    if t.kind = .colon then .hit t t.span.stop {tokens := [t]}
    else .fail .miss

def hasPropertyColon (src : Read.Input) (mode : Mode) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => t.kind == .colon

def propertyFinish (ctx : Context) (pos : Nat) (dots key : Option Node) (name : Node)
    (next : Nat) (first : Derivation) (init : Reply Node) : Reply Node :=
  match optReply next init with
  | .fail why => .fail why
  | .hit value stop last =>
    markReply .binding_property (if key.isSome then "renamed" else "shorthand") pos
      (.hit (Node.binding ctx dots key name value) stop (first.append last))

def renamedTarget (ctx : Context) (pos : Nat) (dots : Option Node) (key : Node)
    (first : Derivation) (next : Nat) (name : Reply Node) (init : Nat → Reply Node) : Reply Node :=
  match cutReply next name with
  | .fail why => .fail why
  | .hit target p tr => propertyFinish ctx pos dots (some key) target p (first.append tr) (init p)

def renamedKey (src : Read.Input) (ctx : Context) (pos : Nat) (dots : Option Node)
    (first : Derivation) (key : Reply Node) (name init : Nat → Reply Node) : Reply Node :=
  match key with
  | .fail why => .fail why
  | .hit node next tr =>
    match cutReply next (propertyColon src ctx.mode next) with
    | .fail why => .fail why
    | .hit _ p colon => renamedTarget ctx pos dots node ((first.append tr).append colon) p
        (name p) init

def propertyChoice (src : Read.Input) (ctx : Context) (pos : Nat) (dots : Option Node)
    (first : Derivation) (identifier key : Reply Node) (name init : Nat → Reply Node) :
    Reply Node :=
  match identifier with
  | .fail .miss => renamedKey src ctx pos dots first key name init
  | .fail why => .fail why
  | .hit node next tr =>
    if hasPropertyColon src ctx.mode next then renamedKey src ctx pos dots first key name init
    else propertyFinish ctx pos dots none node next (first.append tr) (init next)

def bindingPropertyReply (src : Read.Input) (ctx : Context) (pos : Nat) (rest : Reply Node)
    (identifier key name init : Nat → Reply Node) : Reply Node :=
  match rest with
  | .fail .miss => propertyChoice src ctx pos none {} (identifier pos) (key pos) name init
  | .fail why => .fail why
  | .hit dots next tr => propertyChoice src ctx pos (some dots) tr (identifier next)
      (cutReply next (key next)) name init

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos next stop : Nat}
  {extra : Rule → Bool} {tr : Derivation} {node : Node} {dots key : Option Node}

theorem eval_propertyColon :
    Doc.eval (owner := .binding_property) src.entry src.bytes call ctx pos (tok .colon) =
      propertyColon src ctx.mode pos := by
  rw [tok, Doc.eval, propertyColon]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases hk : t.kind = .colon <;> simp [hk]

theorem eval_negative_propertyColon :
    Doc.eval (owner := .binding_property) src.entry src.bytes call ctx pos (.negative (tok .colon)) =
      if hasPropertyColon src ctx.mode pos then .fail .miss else .hit () pos {} := by
  rw [Doc.eval_negative, eval_propertyColon (src := src), propertyColon, hasPropertyColon]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases hk : t.kind = .colon <;> simp [hk, negativeReply]

theorem propertyFinish_committed {init : Reply Node} :
    propertyFinish ctx pos dots key node next tr init ≠ .fail .miss := by
  cases init with
  | fail why => cases why <;> simp [propertyFinish, optReply, markReply]
  | hit => simp [propertyFinish, optReply, markReply]

private def renamedProduction : Body .binding_property Node :=
  let key : Body .binding_property Node := .ref .property_name
  let pair : Body .binding_property (Option Node × Node) := .choice
    (.map (fun (t, n) => (some t, n)) (.seq (.ref .rest_binding) (.cut key)))
    (.map (fun n => (none, n)) key)
  .tag ⟨"renamed", by decide⟩ (.mapWithContext (fun ctx ((dots, k), _, n, init) =>
    Node.binding ctx dots (some k) n init)
    (.seq pair (.seq (.cut (tok .colon))
      (.seq (.cut (.ref .binding_name)) (opt (.ref .initializer))))))

private def renamedReply (src : Read.Input) (ctx : Context) (pos : Nat) (rest : Reply Node)
    (key name init : Nat → Reply Node) : Reply Node :=
  match rest with
  | .fail .miss => renamedKey src ctx pos none {} (key pos) name init
  | .fail why => .fail why
  | .hit dots next tr =>
    renamedKey src ctx pos (some dots) tr (cutReply next (key next)) name init

private theorem eval_renamedProduction :
    Doc.eval src.entry src.bytes call ctx pos renamedProduction =
      renamedReply src ctx pos (call .rest_binding ctx pos) (call .property_name ctx)
        (call .binding_name ctx) (call .initializer ctx) := by
  dsimp only [renamedProduction]
  rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext]
  simp only [Doc.eval_opt, eval_propertyColon (src := src), Doc.eval, renamedReply]
  cases call .rest_binding ctx pos with
  | fail why =>
    cases why
    case miss =>
      cases call .property_name ctx pos with
      | fail => rfl
      | hit k q first =>
        simp only [renamedKey]
        cases propertyColon src ctx.mode q with
        | fail why => cases why <;> rfl
        | hit _ p colon =>
          simp only [cutReply, renamedTarget]
          cases call .binding_name ctx p with
          | fail why => cases why <;> rfl
          | hit n last tr =>
            simp only [propertyFinish]
            cases optReply last (call .initializer ctx last) <;>
              simp [markReply, Derivation.append]
    all_goals rfl
  | hit dots p first =>
    dsimp only
    cases call .property_name ctx p with
    | fail why => cases why <;> rfl
    | hit k q key =>
      simp only [cutReply, renamedKey]
      cases propertyColon src ctx.mode q with
      | fail why => cases why <;> rfl
      | hit _ r colon =>
        simp only [renamedTarget]
        cases call .binding_name ctx r with
        | fail why => cases why <;> rfl
        | hit n last tr =>
          simp only [cutReply, propertyFinish]
          cases optReply last (call .initializer ctx last) <;>
            simp [markReply, Derivation.append]

private def shorthandProduction : Body .binding_property Node :=
  .tag ⟨"shorthand", by decide⟩ (.mapWithContext (fun ctx (rest, name, _, init) =>
    Node.binding ctx rest none name init)
    (.seq (opt (.ref .rest_binding)) (.seq (.ref .binding_identifier)
      (.seq (.negative (tok .colon)) (opt (.ref .initializer))))))

theorem eval_bindingProperty :
    Doc.eval src.entry src.bytes call ctx pos bindingProperty =
      bindingPropertyReply src ctx pos (call .rest_binding ctx pos) (call .binding_identifier ctx)
        (call .property_name ctx) (call .binding_name ctx) (call .initializer ctx) := by
  rw [show bindingProperty = .choice shorthandProduction renamedProduction from rfl,
    Doc.eval_choice, eval_renamedProduction (src := src), shorthandProduction,
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext]
  simp only [Doc.eval_opt, eval_negative_propertyColon (src := src), Doc.eval, renamedReply, bindingPropertyReply]
  cases call .rest_binding ctx pos with
  | fail why =>
    cases why
    case miss =>
      simp only [optReply, propertyChoice]
      cases call .binding_identifier ctx pos with
      | fail why => cases why <;> rfl
      | hit name q tr =>
        dsimp only
        cases hasPropertyColon src ctx.mode q
        · simp only [Bool.false_eq_true, ↓reduceIte, propertyFinish]
          cases call .initializer ctx q with
          | fail why => cases why <;> simp [optReply, markReply, choiceReply, Derivation.append]
          | hit => simp [optReply, markReply, choiceReply, Derivation.append]
        · rfl
    all_goals rfl
  | hit rest p first =>
    simp only [optReply, propertyChoice]
    cases call .binding_identifier ctx p with
    | fail why => cases why <;> rfl
    | hit name q tr =>
      dsimp only
      cases hasPropertyColon src ctx.mode q
      · simp only [Bool.false_eq_true, ↓reduceIte, propertyFinish]
        cases call .initializer ctx q with
        | fail why => cases why <;> simp [optReply, markReply, choiceReply, Derivation.append]
        | hit => simp [optReply, markReply, choiceReply, Derivation.append]
      · rfl

theorem run_incremental_binding_property (d : Nat) (he : extra .binding_property = true) :
    Read.run (incremental extra) src (d + 1) .binding_property ctx pos =
      bindingPropertyReply src ctx pos (Read.run (incremental extra) src d .rest_binding ctx pos)
        (Read.run (incremental extra) src d .binding_identifier ctx)
        (Read.run (incremental extra) src d .property_name ctx)
        (Read.run (incremental extra) src d .binding_name ctx)
        (Read.run (incremental extra) src d .initializer ctx) := by
  rw [Read.incremental_step (body := bindingProperty) he rfl (by decide), Read.eval]
  exact eval_bindingProperty (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
