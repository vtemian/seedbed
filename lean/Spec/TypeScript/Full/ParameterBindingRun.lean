import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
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

def parameterQuestionReply (src : Read.Input) (ctx : Context) (pos : Nat) : Reply (Option Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .question then
      .hit (some (Node.inContext ctx t.span .questionToken .nil)) t.span.stop
        ⟨[t], [⟨.parameter, "optional", pos, t.span.stop⟩]⟩
    else .hit none pos {}

def parameterTail (src : Read.Input) (call : Call Value) (ctx : Context) (dots : Option Node)
    (name : Node) (pos : Nat) : Reply Node :=
  match parameterQuestionReply src ctx pos with
  | .fail why => .fail why
  | .hit question q tr =>
    prependReply tr (parameterTypeReply call ctx dots name question q (call .annotation ctx q))

def parameterContinue (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat)
    (head : Reply (Option Node × Node)) : Reply Node :=
  match head with
  | .fail why => .fail why
  | .hit (dots, name) q tr =>
    prependReply { tr with marks := ⟨.parameter, "binding", pos, q⟩ :: tr.marks }
      (parameterTail src call ctx dots name q)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

theorem parameterBindingReply_prepend (mods : Option (Items Node)) (tr : Derivation)
    (body : Reply Node) :
    parameterBindingReply mods (prependReply tr body) =
      prependReply tr (parameterBindingReply mods body) := by
  cases body <;> rfl

theorem eval_parameterQuestionReply :
    Doc.eval src.entry src.bytes call ctx pos (opt parameterQuestion) = parameterQuestionReply src ctx pos := by
  rw [Doc.eval_opt, parameterQuestion, Doc.eval_tag, ite_eq_left (by rfl)]
  unfold tokenNode
  rw [Doc.eval_mapWithContext, tok, Doc.eval, parameterQuestionReply.eq_def]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .question <;> simp [h, optReply, markReply]

theorem eval_bindingParameter :
    Doc.eval src.entry src.bytes call ctx pos bindingParameter =
      parameterContinue src call ctx pos
        (parameterReadHead src call ctx pos (call .rest_parameter ctx pos)) := by
  rw [bindingParameter, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl),
    eval_parameterReadHead (src := src), parameterContinue.eq_def]
  cases parameterReadHead src call ctx pos (call .rest_parameter ctx pos) with
  | fail => rfl
  | hit pair q first =>
    obtain ⟨dots, name⟩ := pair
    dsimp only [markReply, parameterTail]
    rw [Doc.eval, eval_parameterQuestionReply (src := src)]
    cases parameterQuestionReply src ctx q with
    | fail => rfl
    | hit question r middle =>
      dsimp only [parameterTypeReply]
      rw [Doc.eval, Doc.eval_opt, parameterType, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
      cases optReply r (markReply .parameter "annotation" r (call .annotation ctx r)) with
      | fail => rfl
      | hit ty next last =>
        dsimp only [parameterInitReply]
        rw [Doc.eval, Doc.eval_opt, parameterDefaultValue, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
        cases optReply next (markReply .parameter "default" next (call .initializer ctx next)) with
        | fail => rfl
        | hit => simp [Doc.eval_here, prependReply, Derivation.append]

theorem incremental_this_parameter_miss_bound
    (miss : Read.run (incremental extra) src d .this_parameter ctx pos = .fail .miss) :
    pos ≤ src.bytes.length := by
  cases d with
  | zero => cases miss
  | succ d =>
    cases on : extra .this_parameter with
    | false => rw [Read.incremental_pending rfl on] at miss; simp at miss
    | true =>
      rw [run_incremental_this_parameter d on, thisParameterReply] at miss
      cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | error => rw [hs] at miss; cases miss
      | ok t =>
        have bounds := (Read.scan_valid (src := src) hs).1.1.bounds
        exact Nat.le_trans bounds.1 bounds.2

end Spec.TypeScript.Full
