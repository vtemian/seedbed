import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def assignmentRight (ctx : Context) (left : Node) (pos : Nat) (op : Node) (next : Nat)
    (middle : Derivation) (right : Reply Node) : Reply Node :=
  match cutReply next right with
  | .fail why => .fail why
  | .hit value stop last =>
    .hit (Node.binaryWithToken ctx left op value) stop
      ⟨middle.tokens ++ last.tokens,
        ⟨.assignment_expression, "assign", pos, stop⟩ :: (middle.marks ++ last.marks)⟩

def assignmentRest (ctx : Context) (left : Node) (pos : Nat) (operator : Reply Node)
    (right : Nat → Reply Node) : Reply Node :=
  match operator with
  | .fail .miss => .hit left pos {}
  | .fail why => .fail why
  | .hit op next middle => assignmentRight ctx left pos op next middle (right next)

def assignmentFallbackReply (ctx : Context) (pos : Nat) (head : Reply Node)
    (ops right : Nat → Reply Node) : Reply Node :=
  bindReply (markReply .assignment_expression "conditional" pos head) (fun left q =>
    if left.kind.isLeftHandSide then assignmentRest ctx left q (ops q) right
    else .hit left q {})

def assignmentReply (pos : Nat) (first arrow fallback : Reply Node) : Reply Node :=
  choiceReply (markReply .assignment_expression "yield" pos first)
    (choiceReply (markReply .assignment_expression "arrow" pos arrow) fallback)

variable {call : Call Value} {ctx : Context} {pos q p stop : Nat} {extra : Rule → Bool}
  {head : Reply Node} {ops right : Nat → Reply Node} {left op value : Node}
  {first middle last : Derivation}

theorem assignmentReply_fallback {y a fallback : Reply Node}
    (hy : y = .fail .miss) (ha : a = .fail .miss) :
    assignmentReply pos y a fallback = fallback := by
  subst y
  subst a
  rfl

theorem assignmentFallbackReply_fail {why : Failure} (fail : head = .fail why) :
    assignmentFallbackReply ctx pos head ops right = .fail why := by
  subst head
  rfl

theorem assignmentFallbackReply_skip (hit : head = .hit left q first)
    (skip : left.kind.isLeftHandSide = false) :
    assignmentFallbackReply ctx pos head ops right =
      .hit left q { first with marks := ⟨.assignment_expression, "conditional", pos, q⟩ :: first.marks } := by
  simp [assignmentFallbackReply, hit, markReply, bindReply, skip, Derivation.append]

theorem assignmentFallbackReply_hit (hit : head = .hit left q first)
    (allow : left.kind.isLeftHandSide = true) :
    assignmentFallbackReply ctx pos head ops right =
      prependReply { first with marks := ⟨.assignment_expression, "conditional", pos, q⟩ :: first.marks }
        (assignmentRest ctx left q (ops q) right) := by
  simp only [assignmentFallbackReply, hit, markReply, bindReply, allow, ↓reduceIte]
  cases assignmentRest ctx left q (ops q) right <;> rfl

theorem assignmentFallbackReply_operator_miss (hit : head = .hit left q first)
    (allow : left.kind.isLeftHandSide = true) (miss : ops q = .fail .miss) :
    assignmentFallbackReply ctx pos head ops right =
      .hit left q { first with marks := ⟨.assignment_expression, "conditional", pos, q⟩ :: first.marks } := by
  rw [assignmentFallbackReply_hit hit allow, miss]
  simp [assignmentRest, prependReply, Derivation.append]

theorem assignmentRest_hit {operator : Reply Node} (hit : operator = .hit op p middle) :
    assignmentRest ctx left q operator right = assignmentRight ctx left q op p middle (right p) := by
  subst operator
  rfl

theorem assignmentRight_miss :
    assignmentRight ctx left q op p middle (.fail .miss) = .fail (.syntaxError p) := rfl

theorem assignmentRight_pending (r : Rule) :
    assignmentRight ctx left q op p middle (.fail (.pending r)) = .fail (.pending r) := rfl

theorem assignmentRight_hit :
    assignmentRight ctx left q op p middle (.hit value stop last) =
      .hit (Node.binaryWithToken ctx left op value) stop
        ⟨middle.tokens ++ last.tokens,
          ⟨.assignment_expression, "assign", q, stop⟩ :: (middle.marks ++ last.marks)⟩ := rfl

theorem eval_assignmentFallbackReply {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos assignmentFallback =
      assignmentFallbackReply ctx pos (call .conditional_expression ctx pos)
        (call .assignment_operator ctx) (call .assignment_expression ctx) := by
  rw [assignmentFallback, Doc.eval_mapWithContext, Doc.eval, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    assignmentFallbackReply]
  cases call .conditional_expression ctx pos with
  | fail => rfl
  | hit left q first =>
    by_cases allow : left.kind.isLeftHandSide = true
    case neg => simp [allow, markReply, bindReply, Derivation.append]
    simp only [markReply, bindReply, allow, ↓reduceIte]
    rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval_ref]
    cases call .assignment_operator ctx q with
    | fail why =>
      cases why <;> try rfl
      simp [markReply, assignmentRest, Derivation.append]
    | hit op p middle =>
      dsimp only [assignmentRest]
      rw [Doc.eval_cut, Doc.eval_ref]
      cases call .assignment_expression ctx p with
      | fail why => cases why <;> rfl
      | hit => rfl

theorem eval_assignmentReply {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos assignmentExpression =
      assignmentReply pos (call .yield_expression ctx pos) (call .arrow_function ctx pos)
        (assignmentFallbackReply ctx pos (call .conditional_expression ctx pos)
          (call .assignment_operator ctx) (call .assignment_expression ctx)) := by
  rw [assignmentExpression, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref,
    Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref, eval_assignmentFallbackReply (src := src), assignmentReply]

theorem runFrom_incremental_assignment_expression {src : Source} {entry : Option Nat} (d : Nat)
    (on : extra .assignment_expression = true) :
    runFrom (incremental extra) src (d + 1) entry .assignment_expression ctx pos =
      assignmentReply pos (runFrom (incremental extra) src d entry .yield_expression ctx pos)
        (runFrom (incremental extra) src d entry .arrow_function ctx pos)
        (assignmentFallbackReply ctx pos
          (runFrom (incremental extra) src d entry .conditional_expression ctx pos)
          (runFrom (incremental extra) src d entry .assignment_operator ctx)
          (runFrom (incremental extra) src d entry .assignment_expression ctx)) := by
  have keep : jsdocEntry entry .assignment_expression pos = entry := by cases entry <;> rfl
  have stable : assignmentExpression.inJSDoc entry = assignmentExpression := by cases entry <;> rfl
  rw [incremental_step (body := assignmentExpression) on rfl, keep, stable, ← Doc.eval_plain]
  exact eval_assignmentReply (src := ⟨src, none, .typescript⟩)
    (call := runFrom (incremental extra) src d entry)

theorem run_incremental_assignment_expression {src : Read.Input} (d : Nat) (on : extra .assignment_expression = true) :
    Read.run (incremental extra) src (d + 1) .assignment_expression ctx pos =
      assignmentReply pos (Read.run (incremental extra) src d .yield_expression ctx pos)
        (Read.run (incremental extra) src d .arrow_function ctx pos)
        (assignmentFallbackReply ctx pos (Read.run (incremental extra) src d .conditional_expression ctx pos)
          (Read.run (incremental extra) src d .assignment_operator ctx)
          (Read.run (incremental extra) src d .assignment_expression ctx)) := by
  rw [Read.incremental_step (body := assignmentExpression) on rfl (by decide), Read.eval]
  exact eval_assignmentReply (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
