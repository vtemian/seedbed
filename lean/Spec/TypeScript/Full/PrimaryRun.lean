import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.Full.GroupRun

namespace Spec.TypeScript.Full

open Initial

inductive PrimaryRoute where
  | newTarget | classHead | functionHead | atom
  deriving BEq, DecidableEq, Repr

def primaryRoute : TokenKind → PrimaryRoute
  | .kwNew => .newTarget
  | .kwClass | .at => .classHead
  | .kwFunction | .kwAsync => .functionHead
  | _ => .atom

def primaryAtomReply (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .primary_expression "literal" pos (call .literal ctx pos)) <|
  choiceReply (markReply .primary_expression "this" pos (call .this_expression ctx pos)) <|
  choiceReply (markReply .primary_expression "super" pos (call .super_keyword ctx pos)) <|
  choiceReply (markReply .primary_expression "private" pos (call .private_name ctx pos)) <|
  choiceReply (markReply .primary_expression "name" pos (call .identifier_reference ctx pos))
    (.fail .miss)

def primaryTail (call : Call Value) (ctx : Context) (pos : Nat) (route : PrimaryRoute) : Reply Node :=
  let atom := primaryAtomReply call ctx pos
  let decl := match route with
    | .classHead =>
      choiceReply (markReply .primary_expression "class" pos (call .class_expression ctx pos)) atom
    | .functionHead =>
      choiceReply (markReply .primary_expression "function" pos (call .function_expression ctx pos)) atom
    | _ => atom
  let ctor := choiceReply (markReply .primary_expression "new" pos (call .new_expression ctx pos)) decl
  let rest := match route with
    | .newTarget =>
      choiceReply (markReply .primary_expression "new_target" pos (call .meta_property ctx pos)) ctor
    | _ => ctor
  choiceReply (markReply .primary_expression "array" pos (call .array_literal ctx pos)) <|
  choiceReply (markReply .primary_expression "object" pos (call .object_literal ctx pos)) <|
  choiceReply (markReply .primary_expression "template" pos (call .template_expression ctx pos)) rest

def primaryReply (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftParen then
      groupFinish src ctx pos t (call .expression (ctx.enter .allowIn) t.span.stop)
    else primaryTail call ctx pos (primaryRoute t.kind)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem choice_end (a : Reply Node) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem choice_committed {a b : Reply Node} (committed : a ≠ .fail .miss) :
    choiceReply a b = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (committed rfl)

theorem eval_primaryAtom :
    Doc.eval src.entry src.bytes call ctx pos primaryAtom = primaryAtomReply call ctx pos := by
  simp only [primaryAtom, Doc.eval_choice, Doc.eval_tag, Doc.eval_ref, primaryAtomReply, choice_end]
  rfl

private theorem guarded_primary {test : Context → Token → Bool} {t : Token}
    {body : Body .primary_expression Node} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (.map Prod.snd (.seq (.guard test (.peek .normal)) body)) =
      if test ctx t then Doc.eval src.entry src.bytes call ctx pos body else .fail .miss := by
  rw [Doc.eval, Doc.eval, Doc.peek_guard test hs]
  by_cases allowed : test ctx t = true
  · simp only [ite_eq_left allowed]
    cases Doc.eval src.entry src.bytes call ctx pos body <;> rfl
  · simp only [ite_eq_right allowed]

private theorem primaryRoute_guards (k : TokenKind) :
    (k == .kwNew) = (primaryRoute k == .newTarget) ∧
    (k == .kwClass || k == .at) = (primaryRoute k == .classHead) ∧
    (k == .kwFunction || k == .kwAsync) = (primaryRoute k == .functionHead) := by
  cases k <;> exact ⟨rfl, rfl, rfl⟩

theorem eval_primaryExpression :
    Doc.eval src.entry src.bytes call ctx pos primaryExpression = primaryReply src call ctx pos := by
  rw [primaryExpression, Doc.eval_choice, eval_parenthesizedExpression (src := src), groupReply, primaryReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases left : t.kind = .leftParen
    · simp only [ite_eq_left left]
      exact choice_committed groupFinish_committed
    · simp only [ite_eq_right left, metaStart, nextKind, primaryClass, primaryFunction,
        eval_primaryAtom (src := src), Doc.eval_choice, Doc.eval_tag, guarded_primary hs, Doc.eval_ref]
      obtain ⟨hn, hc, hf⟩ := primaryRoute_guards t.kind
      rw [hn, hc, hf]
      cases primaryRoute t.kind <;> rfl

theorem run_incremental_primary_expression (d : Nat) (on : extra .primary_expression = true) :
    Read.run (incremental extra) src (d + 1) .primary_expression ctx pos =
      primaryReply src (Read.run (incremental extra) src d) ctx pos := by
  rw [Read.incremental_step (body := primaryExpression) on rfl (by decide), Read.eval]
  exact eval_primaryExpression (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
