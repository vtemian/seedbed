import Spec.TypeScript.Full.ParameterBindingHead
import Spec.TypeScript.Full.ThisParameterRun

namespace Spec.TypeScript.Full

open Initial

def parameterBindingReply (front : Option (Items Node)) (binding : Reply Node) : Reply Node :=
  match binding with
  | .fail why => .fail why
  | .hit bare stop tr => .hit (match front with
      | some mods => applyParameterModifiers mods bare
      | none => bare) stop tr

def parameterInitReply (ctx : Context) (dots : Option Node) (name : Node)
    (question ty : Option Node) (pos : Nat) (child : Reply Node) : Reply Node :=
  match optReply pos (markReply .parameter "default" pos child) with
  | .fail why => .fail why
  | .hit init stop tr => .hit (Node.parameter ctx dots name question ty init stop) stop tr

def parameterTypeReply (call : Call Value) (ctx : Context) (dots : Option Node) (name : Node)
    (question : Option Node) (pos : Nat) (child : Reply Node) : Reply Node :=
  match optReply pos (markReply .parameter "annotation" pos child) with
  | .fail why => .fail why
  | .hit ty q tr =>
    prependReply tr (parameterInitReply ctx dots name question ty q (call .initializer ctx q))

def parameterQuestionReply (src : Source) (ctx : Context) (pos : Nat) : Reply (Option Node) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .question then
      .hit (some (Node.inContext ctx t.span .questionToken .nil)) t.span.stop
        ⟨[t], [⟨.parameter, "optional", pos, t.span.stop⟩]⟩
    else .hit none pos {}

def parameterTail (src : Source) (call : Call Value) (ctx : Context) (dots : Option Node)
    (name : Node) (pos : Nat) : Reply Node :=
  match parameterQuestionReply src ctx pos with
  | .fail why => .fail why
  | .hit question q tr =>
    prependReply tr (parameterTypeReply call ctx dots name question q (call .annotation ctx q))

def parameterContinue (src : Source) (call : Call Value) (ctx : Context) (pos : Nat)
    (head : Reply (Option Node × Node)) : Reply Node :=
  match head with
  | .fail why => .fail why
  | .hit (dots, name) q tr =>
    prependReply { tr with marks := ⟨.parameter, "binding", pos, q⟩ :: tr.marks }
      (parameterTail src call ctx dots name q)

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem parameterBindingReply_prepend (mods : Option (Items Node)) (tr : Derivation)
    (body : Reply Node) :
    parameterBindingReply mods (prependReply tr body) =
      prependReply tr (parameterBindingReply mods body) := by
  cases body <;> rfl

theorem eval_parameterQuestionReply :
    eval src call ctx pos (opt parameterQuestion) = parameterQuestionReply src ctx pos := by
  rw [eval_opt, parameterQuestion, eval_tag, ite_eq_left (by rfl), tokenNode,
    eval_mapWithContext, tok, eval, parameterQuestionReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .question
    · have ne : t.kind ≠ .eof := by rw [h]; decide
      rw [ite_eq_left (And.intro h ne), ite_eq_left h]
      rfl
    · simp [h, optReply, markReply]

theorem eval_bindingParameter :
    eval src call ctx pos bindingParameter =
      parameterContinue src call ctx pos
        (parameterReadHead src call ctx pos (call .rest_parameter ctx pos)) := by
  rw [bindingParameter, eval_mapWithContext, eval, eval_tag, ite_eq_left (by rfl),
    eval_parameterReadHead, parameterContinue]
  cases parameterReadHead src call ctx pos (call .rest_parameter ctx pos) with
  | fail => rfl
  | hit pair q first =>
    obtain ⟨dots, name⟩ := pair
    dsimp only [markReply, parameterTail]
    rw [eval, eval_parameterQuestionReply]
    cases parameterQuestionReply src ctx q with
    | fail => rfl
    | hit question r middle =>
      dsimp only [parameterTypeReply]
      rw [eval, eval_opt, parameterType, eval_tag, ite_eq_left (by rfl), eval_ref]
      cases optReply r (markReply .parameter "annotation" r (call .annotation ctx r)) with
      | fail => rfl
      | hit ty next last =>
        dsimp only [parameterInitReply]
        rw [eval, eval_opt, parameterDefaultValue, eval_tag, ite_eq_left (by rfl), eval_ref]
        cases optReply next (markReply .parameter "default" next (call .initializer ctx next)) with
        | fail => rfl
        | hit => simp [eval_here, prependReply, Derivation.append]

theorem incremental_this_parameter_miss_bound
    (miss : run (incremental extra) src d .this_parameter ctx pos = .fail .miss) :
    pos ≤ src.length := by
  cases d with
  | zero => cases miss
  | succ d =>
    cases on : extra .this_parameter with
    | false => rw [run, incremental_pending rfl on] at miss; simp at miss
    | true =>
      rw [run_incremental_this_parameter d on, thisParameterReply] at miss
      cases hs : scan src pos .normal ctx.mode with
      | error => rw [hs] at miss; cases miss
      | ok t =>
        have bounds := (scan_valid hs).1.1.bounds
        exact Nat.le_trans bounds.1 bounds.2

end Spec.TypeScript.Full
