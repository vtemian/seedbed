import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Full.BindingEval

namespace Spec.TypeScript.Full

open Initial

def bindingElementFinish (ctx : Context) (pos : Nat) (dots : Option Node) (name : Node)
    (next : Nat) (first : Derivation) (init : Reply Node) : Reply Node :=
  match optReply next init with
  | .fail why => .fail why
  | .hit value stop last =>
    markReply .binding_element "item" pos
      (.hit (Node.binding ctx dots none name value) stop (first.append last))

def bindingNameFinish (ctx : Context) (pos : Nat) (dots : Option Node) (first : Derivation)
    (child : Reply Node) (init : Nat → Reply Node) : Reply Node :=
  match child with
  | .fail why => .fail why
  | .hit name next tr => bindingElementFinish ctx pos dots name next (first.append tr) (init next)

def bindingRestReply (ctx : Context) (pos : Nat) (rest : Reply Node)
    (name init : Nat → Reply Node) : Reply Node :=
  match rest with
  | .fail .miss => bindingNameFinish ctx pos none {} (name pos) init
  | .fail why => .fail why
  | .hit dots next first =>
    bindingNameFinish ctx pos (some dots) first (cutReply next (name next)) init

def bindingElementReply (src : Read.Input) (ctx : Context) (pos : Nat) (rest : Reply Node)
    (name init : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .comma then
      .hit (Node.inContext ctx ⟨pos, pos⟩ .omittedExpression .nil) t.span.stop
        ⟨[t], [⟨.binding_element, "elision", pos, t.span.stop⟩]⟩
    else bindingRestReply ctx pos rest name init

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos next stop : Nat}
  {extra : Rule → Bool} {tr : Derivation} {node : Node} {rest : Reply Node}
  {name init : Nat → Reply Node}

private def bindingItem : Body .binding_element Node :=
  let target : Body .binding_element Node := .ref .binding_name
  let pair : Body .binding_element (Option Node × Node) := .choice
    (.map (fun (t, n) => (some t, n)) (.seq (.ref .rest_binding) (.cut target)))
    (.map (fun n => (none, n)) target)
  .tag ⟨"item", by decide⟩ (.mapWithContext (fun ctx ((dots, n), value) =>
    Node.binding ctx dots none n value) (.seq pair (opt (.ref .initializer))))

private theorem eval_bindingItem :
    Doc.eval src.entry src.bytes call ctx pos bindingItem =
      bindingRestReply ctx pos (call .rest_binding ctx pos) (call .binding_name ctx)
        (call .initializer ctx) := by
  dsimp only [bindingItem]
  rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext]
  simp only [Doc.eval_opt, Doc.eval, bindingRestReply]
  cases call .rest_binding ctx pos with
  | fail why =>
    cases why
    case miss =>
      cases call .binding_name ctx pos with
      | fail => rfl
      | hit n q first =>
        simp only [bindingNameFinish, bindingElementFinish]
        cases optReply q (call .initializer ctx q) <;> rfl
    all_goals rfl
  | hit dots q first =>
    dsimp only
    cases call .binding_name ctx q with
    | fail why => cases why <;> rfl
    | hit n last second =>
      simp only [cutReply, bindingNameFinish, bindingElementFinish]
      cases optReply last (call .initializer ctx last) <;> rfl

theorem eval_bindingElement :
    Doc.eval src.entry src.bytes call ctx pos bindingElement =
      bindingElementReply src ctx pos (call .rest_binding ctx pos)
        (call .binding_name ctx) (call .initializer ctx) := by
  rw [show bindingElement = .choice (elision ⟨"elision", by decide⟩) bindingItem from rfl,
    Doc.eval_choice, eval_bindingItem (src := src), elision, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval_mapWithContext, Doc.eval, Doc.eval_here, bindingElementReply]
  simp only [tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hc : t.kind = .comma <;> simp [hc, choiceReply, markReply, Derivation.append]

theorem run_incremental_binding_element (d : Nat) (he : extra .binding_element = true) :
    Read.run (incremental extra) src (d + 1) .binding_element ctx pos =
      bindingElementReply src ctx pos (Read.run (incremental extra) src d .rest_binding ctx pos)
        (Read.run (incremental extra) src d .binding_name ctx)
        (Read.run (incremental extra) src d .initializer ctx) := by
  rw [Read.incremental_step (body := bindingElement) he rfl (by decide), Read.eval]
  exact eval_bindingElement (src := src) (call := Read.run (incremental extra) src d)

theorem bindingRestReply_cut (dots : Node) (h : name next = .fail .miss) :
    bindingRestReply ctx pos (.hit dots next tr) name init = .fail (.syntaxError next) := by
  rw [bindingRestReply, h]
  rfl

theorem bindingElementFinish_miss (dots : Option Node) :
    bindingElementFinish ctx pos dots node next tr (.fail .miss) =
      .hit (Node.binding ctx dots none node none) next
        ⟨tr.tokens, ⟨.binding_element, "item", pos, next⟩ :: tr.marks⟩ := by
  simp [bindingElementFinish, optReply, markReply, Derivation.append]

theorem bindingElementFinish_pending (dots : Option Node) (r : Rule) :
    bindingElementFinish ctx pos dots node next tr (.fail (.pending r)) = .fail (.pending r) := rfl

private theorem bindingRestReply_kind (hit : bindingRestReply ctx pos rest name init = .hit node stop tr) :
    node.kind = .bindingElement := by
  have finish : ∀ dots first child, bindingNameFinish ctx pos dots first child init =
      .hit node stop tr → node.kind = .bindingElement := by
    intro dots first child ok
    unfold bindingNameFinish at ok
    split at ok
    · contradiction
    · unfold bindingElementFinish at ok
      split at ok
      · contradiction
      · rw [markReply] at ok
        cases ok
        rfl
  unfold bindingRestReply at hit
  split at hit
  · exact finish _ _ _ hit
  · contradiction
  · exact finish _ _ _ hit

theorem bindingElementReply_omitted_iff
    (hit : bindingElementReply src ctx pos rest name init = .hit node stop tr) :
    node.kind = .omittedExpression ↔
      ∃ t : Token, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .comma ∧
        node.span = ⟨pos, pos⟩ ∧ stop = t.span.stop ∧
        tr = ⟨[t], [⟨.binding_element, "elision", pos, t.span.stop⟩]⟩ := by
  unfold bindingElementReply at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hc =>
      cases hit
      exact ⟨fun _ => ⟨t, hs, hc, rfl, rfl, rfl⟩, fun _ => rfl⟩
    next hc =>
      simp [bindingRestReply_kind hit, hs, hc]

end Spec.TypeScript.Full
