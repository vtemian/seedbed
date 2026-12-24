import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JsxDispatchEval

namespace Spec.TypeScript.Full

open Initial

def jsxRootRead (ctx : Context) (call : Call Value) (pos : Nat) : Reply Node :=
  choiceReply (call .jsx_fragment ctx pos) (call .jsx_element ctx pos)

def jsxRootResult (src : Read.Input) (ctx : Context) (update : Bool) (pos : Nat)
    (a : Reply Node) : Reply Node :=
  if update then
    markReply .update_expression "jsx" pos
      (match cutReply pos a with
       | .fail why => .fail why
       | .hit n stop tr =>
         match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
         | .error e => .fail (.lexical e)
         | .ok t => if t.kind == .less then .fail (.syntaxError n.span.start)
           else .hit n stop tr)
  else markReply .unary_expression "jsx" pos (cutReply pos a)

def jsxRootUpdate (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  let inner := ctx.enter (.jsx .expression)
  jsxRootResult src inner true pos (jsxRootRead inner call pos)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem jsxRootUpdate_committed : jsxRootUpdate src ctx pos call ≠ .fail .miss := by
  unfold jsxRootUpdate jsxRootResult
  simp only [↓reduceIte]
  cases jsxRootRead (ctx.enter (.jsx .expression)) call pos with
  | fail why => cases why <;> simp [cutReply, markReply]
  | hit v q tr =>
    simp only [cutReply, Context.enter_mode]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => simp [markReply]
    | ok t => cases h : (t.kind == .less) <;> simp [h, markReply]

theorem jsxRootUpdate_first (other : Reply Node) :
    choiceReply (jsxRootUpdate src ctx pos call) other = jsxRootUpdate src ctx pos call := by
  cases h : jsxRootUpdate src ctx pos call with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (jsxRootUpdate_committed h)

theorem jsxRootUpdate_eval (mode : ctx.mode = .tsx)
    (ahead : Doc.eval src.entry src.bytes call ctx pos jsxAhead = .hit () pos {}) :
    Doc.eval src.entry src.bytes call ctx pos jsxUpdate = jsxRootUpdate src ctx pos call := by
  rw [jsxUpdate, Doc.eval_tag, ite_eq_left (by simp [enabled, Rule.alts, group, mode])]
  rw [Doc.eval, Doc.eval, Doc.eval, ahead]
  simp only [Doc.eval_seq, Doc.eval_cut, jsxRoot_result, bindReply]
  unfold jsxRootUpdate jsxRootResult jsxRootRead
  simp only [↓reduceIte, Context.enter_mode]
  cases cutReply pos (choiceReply (call .jsx_fragment (ctx.enter (.jsx .expression)) pos)
      (call .jsx_element (ctx.enter (.jsx .expression)) pos)) with
  | fail => rfl
  | hit value q tr =>
    simp only [Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => rfl
    | ok t =>
      cases h : (t.kind == .less) <;> simp [h, markReply, Derivation.append]

end Spec.TypeScript.Full
