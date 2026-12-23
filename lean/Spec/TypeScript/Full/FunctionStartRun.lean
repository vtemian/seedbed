import Spec.TypeScript.Full.FunctionChoiceRun

namespace Spec.TypeScript.Full

open Initial

def functionAsyncAhead (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok kw =>
    if kw.kind = .kwAsync then
      match scan src kw.span.stop .normal ctx.mode with
      | .error _ => false
      | .ok t => t.kind == .kwFunction && !t.precedingLineBreak
    else false

def functionAsyncMods (ctx : Context) (pos : Nat) (kw : Token) : Items Node :=
  ⟨⟨pos, kw.span.stop⟩, [Node.inContext ctx kw.span .asyncKeyword .nil], false⟩

def functionAsyncStart (src : Source) (ctx : Context) (pos : Nat) : Reply FunctionStart :=
  if functionAsyncAhead src ctx pos then
    bindReply (importWord src ctx pos .kwAsync) fun kw p =>
      bindReply (importWord src ctx p .kwFunction) fun _ q =>
        .hit (kw.span.start, some (functionAsyncMods ctx pos kw)) q {}
  else .fail .miss

def functionPlainStart (keyword : Reply Token) : Reply FunctionStart :=
  bindReply keyword fun kw p => .hit (kw.span.start, none) p {}

def functionKeyword (src : Source) (ctx : Context) (pos : Nat) (isAsync : Bool) : Reply Token :=
  bindReply (importWord src ctx pos .kwFunction) fun kw p =>
    if ctx.flags.asyncModifier == isAsync then .hit kw p {} else .fail .miss

variable {src : Source} {ctx : Context} {pos d : Nat} {call : Call Value}
  {kind : FunctionKind} {extra : Rule → Bool} {r : Rule}

theorem eval_functionKeyword (a : Bool) :
    eval (owner := r) src call ctx pos
      (.guard (fun c _ => c.flags.asyncModifier == a) (typeKeyword .kwFunction)) =
      functionKeyword src ctx pos a := by
  rw [eval, eval_importWord (by decide), functionKeyword]
  cases importWord src ctx pos .kwFunction with
  | fail => rfl
  | hit => cases ctx.flags.asyncModifier <;> cases a <;> simp [bindReply, Derivation.append]

private theorem eval_functionAsyncAhead :
    eval (owner := .function_expression) src call ctx pos
      (.look (.seq (tok .kwAsync)
        (.guard (fun _ t => !t.precedingLineBreak) (tok .kwFunction)))) =
      if functionAsyncAhead src ctx pos then .hit () pos {} else .fail .miss := by
  rw [eval, eval, eval_importToken (by decide), importToken, functionAsyncAhead]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases h : kw.kind = .kwAsync
    case neg => simp [h, Failure.speculate]
    simp only [ite_eq_left h]
    rw [eval, eval_importToken (by decide), importToken]
    cases scan src kw.span.stop .normal ctx.mode with
    | error => rfl
    | ok t =>
      by_cases good : t.kind = .kwFunction <;> cases line : t.precedingLineBreak <;>
        simp [good, line, Failure.speculate]

theorem eval_functionExpressionStart (a : Bool) :
    eval src call ctx pos (functionExpressionStart a) =
      if a then functionAsyncStart src ctx pos
      else functionPlainStart (importWord src ctx pos .kwFunction) := by
  cases a with
  | false => simp only [functionExpressionStart, Bool.false_eq_true, ↓reduceIte,
      eval_map, eval_importWord (k := .kwFunction) (by decide), functionPlainStart]
  | true =>
    simp only [functionExpressionStart, ↓reduceIte, eval_importMap, eval_seq, eval_here,
      eval_functionAsyncAhead, eval_importWord (k := .kwAsync) (by decide),
      eval_importWord (k := .kwFunction) (by decide), bindReply_assoc, bindReply_pure,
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
