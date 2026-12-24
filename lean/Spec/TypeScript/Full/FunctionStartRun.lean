import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.FunctionChoiceRun

namespace Spec.TypeScript.Full

open Initial

def functionAsyncAhead (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok kw =>
    if kw.kind = .kwAsync then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
      | .error _ => false
      | .ok t => t.kind == .kwFunction && !t.precedingLineBreak
    else false

def functionAsyncMods (ctx : Context) (pos : Nat) (kw : Token) : Items Node :=
  ⟨⟨pos, kw.span.stop⟩, [Node.inContext ctx kw.span .asyncKeyword .nil], false⟩

def functionAsyncStart (src : Read.Input) (ctx : Context) (pos : Nat) : Reply FunctionStart :=
  if functionAsyncAhead src ctx pos then
    bindReply (importWord src ctx pos .kwAsync) fun kw p =>
      bindReply (importWord src ctx p .kwFunction) fun _ q =>
        .hit (kw.span.start, some (functionAsyncMods ctx pos kw)) q {}
  else .fail .miss

def functionPlainStart (keyword : Reply Token) : Reply FunctionStart :=
  bindReply keyword fun kw p => .hit (kw.span.start, none) p {}

def functionKeyword (src : Read.Input) (ctx : Context) (pos : Nat) (isAsync : Bool) : Reply Token :=
  bindReply (importWord src ctx pos .kwFunction) fun kw p =>
    if ctx.flags.asyncModifier == isAsync then .hit kw p {} else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {kind : FunctionKind} {extra : Rule → Bool} {r : Rule}

theorem eval_functionKeyword (a : Bool) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos
      (.guard (fun c _ => c.flags.asyncModifier == a) (typeKeyword .kwFunction)) =
      functionKeyword src ctx pos a := by
  rw [Doc.eval, eval_importWord (src := src) (by decide), functionKeyword]
  cases importWord src ctx pos .kwFunction with
  | fail => rfl
  | hit => cases ctx.flags.asyncModifier <;> cases a <;> simp [bindReply, Derivation.append]

private theorem eval_functionAsyncAhead :
    Doc.eval (owner := .function_expression) src.entry src.bytes call ctx pos
      (.look (.seq (tok .kwAsync)
        (.guard (fun _ t => !t.precedingLineBreak) (tok .kwFunction)))) =
      if functionAsyncAhead src ctx pos then .hit () pos {} else .fail .miss := by
  rw [Doc.eval, Doc.eval, eval_importToken (src := src) (by decide), importToken, functionAsyncAhead]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok kw =>
    by_cases h : kw.kind = .kwAsync
    case neg => simp [h, Failure.speculate]
    simp only [ite_eq_left h]
    rw [Doc.eval, eval_importToken (src := src) (by decide), importToken]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
    | error => rfl
    | ok t =>
      by_cases good : t.kind = .kwFunction <;> cases line : t.precedingLineBreak <;>
        simp [good, line, Failure.speculate]

theorem eval_functionExpressionStart (a : Bool) :
    Doc.eval src.entry src.bytes call ctx pos (functionExpressionStart a) =
      if a then functionAsyncStart src ctx pos
      else functionPlainStart (importWord src ctx pos .kwFunction) := by
  cases a with
  | false => simp only [functionExpressionStart, Bool.false_eq_true, ↓reduceIte,
      Doc.eval_map, eval_importWord (src := src) (k := .kwFunction) (by decide), functionPlainStart]
  | true =>
    simp only [functionExpressionStart, ↓reduceIte, Doc.eval_importMap, Doc.eval_seq, Doc.eval_here,
      eval_functionAsyncAhead (src := src), eval_importWord (src := src) (k := .kwAsync) (by decide),
      eval_importWord (src := src) (k := .kwFunction) (by decide), bindReply_assoc, bindReply_pure,
      functionAsyncStart, functionAsyncMods]
    cases functionAsyncAhead src ctx pos <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bindReply_pure]
    rfl

theorem functionPlain_unmarked (k : TokenKind) :
    FunctionUnmarked (functionPlainStart (importWord src ctx pos k)) := by
  intro v p tr hit
  unfold functionPlainStart importWord at hit
  split at hit
  · cases hit
  split at hit
  · split at hit <;> cases hit
    rfl
  cases hit

theorem functionKeyword_unmarked (a : Bool) :
    FunctionUnmarked (functionPlainStart (functionKeyword src ctx pos a)) := by
  unfold functionKeyword
  by_cases h : (ctx.flags.asyncModifier == a) = true
  · have eq : (bindReply (importWord src ctx pos .kwFunction)
        (fun kw p => if ctx.flags.asyncModifier == a then .hit kw p {} else .fail .miss)) =
        importWord src ctx pos .kwFunction := by
      cases importWord src ctx pos .kwFunction <;> simp [h, bindReply, Derivation.append]
    rw [eq]
    exact functionPlain_unmarked _
  intro v p tr hit
  cases hw : importWord src ctx pos .kwFunction <;> simp [hw, bindReply, functionPlainStart, h] at hit

theorem functionAsync_unmarked : FunctionUnmarked (functionAsyncStart src ctx pos) := by
  intro v p tr hit
  unfold functionAsyncStart at hit
  split at hit
  · unfold importWord at hit
    split at hit
    · cases hit
    split at hit
    · split at hit
      · cases hit
      simp only [import_bind_hit] at hit
      split at hit
      · cases hit
      split at hit
      · split at hit <;> cases hit
        rfl
      cases hit
    cases hit
  cases hit

end Spec.TypeScript.Full
