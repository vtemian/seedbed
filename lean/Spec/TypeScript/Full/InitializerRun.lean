import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.TypeAssertionEval

namespace Spec.TypeScript.Full

open Initial

def missingExpressionReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => .fail (.syntaxError (if t.kind == .eof then pos else t.span.start))

def recoverExpression (src : Source) (ctx : Context) (pos : Nat) (child : Reply Node) : Reply Node :=
  choiceReply child (missingExpressionReply src ctx pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem recoverExpression_miss :
    recoverExpression src ctx pos (.fail .miss) = missingExpressionReply src ctx pos := rfl

theorem initializerFinish_missing (start : Nat) (equal : Token) :
    initializerFinish start equal (missingExpressionReply src ctx pos) =
      missingExpressionReply src ctx pos := by
  unfold missingExpressionReply
  cases scan src pos .normal ctx.mode <;> rfl

theorem eval_initializerTarget_recover :
    eval src call ctx pos initializerTarget =
      initializerTargetReply src ctx pos
        (recoverExpression src ctx pos (call .assignment_expression ctx pos)) := by
  unfold initializerTargetReply recoverExpression missingExpressionReply
  cases hp : ctx.flags.typeProbe with
  | false =>
    simp [initializerTarget_strict hp, missingExpression_result]
    rfl
  | true =>
    simp [initializerTarget_probe hp, missingExpression_result]
    rfl

private theorem cut_recovered_target {child : Reply Node} :
    cutReply pos (initializerTargetReply src ctx pos (recoverExpression src ctx pos child)) =
      initializerTargetReply src ctx pos (recoverExpression src ctx pos child) := by
  have keep : cutReply pos (recoverExpression src ctx pos child) =
      recoverExpression src ctx pos child := by
    cases child with
    | hit => rfl
    | fail why =>
      cases why <;> try rfl
      rw [recoverExpression_miss]
      unfold missingExpressionReply
      cases scan src pos .normal ctx.mode <;> rfl
  unfold initializerTargetReply
  split
  · cases scan src pos .normal ctx.mode with
    | error => rfl
    | ok t =>
      dsimp only
      split <;> first | rfl | exact keep
  · exact keep

theorem eval_initializer_recover :
    eval src call ctx pos initializer =
      initializerReply src ctx pos (fun p => recoverExpression src (ctx.enter .freshAssignment) p
        (call .assignment_expression (ctx.enter .freshAssignment) p)) := by
  rw [initializer, eval_tag, ite_eq_left (by rfl), eval, eval, tok, eval, initializerReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .equal
    · have htok : t.kind = .equal ∧ t.kind ≠ .eof := ⟨hk, by rw [hk]; decide⟩
      simp only [ite_eq_left htok, ite_eq_left hk]
      rw [eval_cut, eval_within, eval_initializerTarget_recover, cut_recovered_target]
      cases initializerTargetReply src (ctx.enter .freshAssignment) t.span.stop
        (recoverExpression src (ctx.enter .freshAssignment) t.span.stop
          (call .assignment_expression (ctx.enter .freshAssignment) t.span.stop)) <;> rfl
    · simp [hk, markReply]

theorem run_incremental_initializer_recover (d : Nat) (on : extra .initializer = true) :
    run (incremental extra) src (d + 1) .initializer ctx pos =
      initializerReply src ctx pos (fun p => recoverExpression src (ctx.enter .freshAssignment) p
        (run (incremental extra) src d .assignment_expression (ctx.enter .freshAssignment) p)) := by
  rw [run, incremental_step (body := initializer) on rfl]
  exact eval_initializer_recover (call := run (incremental extra) src d)

namespace InitializerExamples

private def absent (text : String) (ctx : Context := .root .ts) : Reply Node :=
  eval (ascii text) (fun _ _ _ => .fail .miss) ctx 0 initializer

example : (match absent " =  ]", absent " = // tail", absent " = /*" with
    | .fail (.syntaxError 4), .fail (.syntaxError 2), .fail (.lexical ⟨.unterminatedComment, 5⟩) => true
    | _, _, _ => false) = true := by decide +kernel

example : (match absent " =  ]" ((Context.root .tsx).enter .typeProbe) with
    | .hit n 2 tr => n.kind == .identifier && n.span == ⟨2, 2⟩ && tr.tokens.map Token.kind == [.equal]
    | _ => false) = true := by decide +kernel

end InitializerExamples

end Spec.TypeScript.Full
