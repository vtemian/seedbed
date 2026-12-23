import Spec.TypeScript.Full.ArrayElementRun

namespace Spec.TypeScript.Full

open Initial

inductive CollectionForm where
  | array | object
  deriving DecidableEq, Repr

def CollectionForm.rule : CollectionForm → Rule
  | .array => .array_literal
  | .object => .object_literal

def CollectionForm.label : (f : CollectionForm) → Alternative f.rule
  | .array => ⟨"brackets", by decide⟩
  | .object => ⟨"braces", by decide⟩

def CollectionForm.opening : CollectionForm → TokenKind
  | .array => .leftBracket
  | .object => .leftBrace

def CollectionForm.closing : CollectionForm → TokenKind
  | .array => .rightBracket
  | .object => .rightBrace

def CollectionForm.build (f : CollectionForm) (ctx : Context) (span : Span) (items : Items Node)
    (lineBreak : Bool) : Node :=
  match f with
  | .array => Node.inContext ctx span .arrayLiteralExpression (.many items (.flag lineBreak .nil))
  | .object => Node.inContext ctx span .objectLiteralExpression (.many items (.flag lineBreak .nil))

def collectionClose (f : CollectionForm) (src : Source) (ctx : Context) (start : Nat)
    (lineBreak : Bool) (items : Items Node) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = f.closing then
      .hit (f.build ctx ⟨start, right.span.stop⟩ items lineBreak) right.span.stop {tokens := [right]}
    else .fail (.syntaxError pos)

def collectionFinish (f : CollectionForm) (src : Source) (ctx : Context) (start : Nat)
    (lineBreak : Bool) (answer : Reply (Items Node)) : Reply Node :=
  bindReply answer (collectionClose f src ctx start lineBreak)

def collectionReply (f : CollectionForm) (src : Source) (ctx : Context) (pos : Nat)
    (elements : Nat → Reply (Items Node)) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = f.opening then
      match scan src left.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok peek =>
        markReply f.rule f.label.val pos (prependReply {tokens := [left]}
          (collectionFinish f src ctx left.span.start peek.precedingLineBreak
            (cutReply left.span.stop (elements left.span.stop))))
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat} {f : CollectionForm}
  {extra : Rule → Bool} {lineBreak : Bool} {items : Items Node} {answer : Reply (Items Node)}

theorem collectionClose_committed :
    collectionClose f src ctx start lineBreak items pos ≠ .fail .miss := by
  unfold collectionClose
  split
  · simp
  split <;> simp

theorem collectionClose_settled (owner : Rule) :
    collectionClose f src ctx start lineBreak items pos ≠ .fail (.pending owner) := by
  unfold collectionClose
  split
  · simp
  split <;> simp

theorem collectionFinish_committed :
    collectionFinish f src ctx start lineBreak (cutReply pos answer) ≠ .fail .miss := by
  cases answer with
  | fail why => cases why <;> simp [collectionFinish, cutReply, bindReply]
  | hit v q first =>
    simp only [collectionFinish, cutReply, bindReply]
    cases h : collectionClose f src ctx start lineBreak v q with
    | hit => simp
    | fail why =>
      cases why <;> simp
      exact collectionClose_committed h

theorem collectionFinish_hit {q : Nat} {first : Derivation} :
    collectionFinish f src ctx start lineBreak (.hit items q first) =
      prependReply first (collectionClose f src ctx start lineBreak items q) := by
  simp only [collectionFinish, bindReply]
  cases collectionClose f src ctx start lineBreak items q <;> rfl

theorem eval_collection (form : CollectionForm) (inner : Body form.rule (Items Node)) :
    eval src call ctx pos (.tag form.label (.mapWithContext (fun c e =>
      form.build c e.span e.value.2 e.value.1.precedingLineBreak)
      (.delimited (tok form.opening) (.seq (.peek .normal) inner) (tok form.closing)))) =
    collectionReply form src ctx pos (fun p => eval src call ctx p inner) := by
  have on : enabled form.rule form.label ctx = true := by cases form <;> rfl
  rw [eval_tag, ite_eq_left on, eval_mapWithContext, Form.delimited, eval, eval, tok, eval,
    collectionReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = form.opening
    · have he : left.kind ≠ .eof := by rw [hk]; cases form <;> decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [eval, eval_cut, eval, eval]
      cases scan src left.span.stop .normal ctx.mode with
      | error => rfl
      | ok peek =>
        dsimp only
        cases eval src call ctx left.span.stop inner with
        | fail why => cases why <;> rfl
        | hit v q first =>
          simp only [cutReply, collectionFinish, bindReply, collectionClose, tok, eval]
          cases scan src q .normal ctx.mode with
          | error => rfl
          | ok right =>
            have ne : form.closing ≠ .eof := by cases form <;> decide
            by_cases hr : right.kind = form.closing <;>
              simp [hr, ne, markReply, prependReply, Enclosed.span, Derivation.append]
    · simp [hk, markReply]

theorem eval_arrayLiteral :
    eval src call ctx pos arrayLiteral = collectionReply .array src ctx pos (call .array_elements ctx) :=
  eval_collection (call := call) (ctx := ctx) .array (.ref .array_elements)

theorem eval_objectLiteral :
    eval src call ctx pos objectLiteral = collectionReply .object src ctx pos (call .property_list ctx) :=
  eval_collection (call := call) (ctx := ctx) .object (.ref .property_list)

theorem run_incremental_array_literal (d : Nat) (on : extra .array_literal = true) :
    run (incremental extra) src (d + 1) .array_literal ctx pos =
      collectionReply .array src ctx pos (run (incremental extra) src d .array_elements ctx) := by
  rw [run, incremental_step (body := arrayLiteral) on rfl]
  exact eval_arrayLiteral (call := run (incremental extra) src d)

theorem run_incremental_object_literal (d : Nat) (on : extra .object_literal = true) :
    run (incremental extra) src (d + 1) .object_literal ctx pos =
      collectionReply .object src ctx pos (run (incremental extra) src d .property_list ctx) := by
  rw [run, incremental_step (body := objectLiteral) on rfl]
  exact eval_objectLiteral (call := run (incremental extra) src d)

theorem incremental_property_list_span {d stop : Nat} {tr : Derivation}
    (hit : run (incremental extra) src d .property_list ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ := by
  have result := incremental_hit_full hit
  cases d with
  | zero => cases result
  | succ d =>
    change eval src (run grammar src d) ctx pos propertyList = _ at result
    obtain ⟨_, _, inner, _⟩ := eval_tag_hit.mp result
    exact (commaItems_span inner).1

end Spec.TypeScript.Full
