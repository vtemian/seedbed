import Spec.TypeScript.EvalPeek
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def primaryTypeThis (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .kwThis then call .type_predicate ctx pos else .fail .miss

def primaryTypeSuffix (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .primary_type "asserts" pos (call .asserts_predicate ctx pos)) <|
  choiceReply (markReply .primary_type "this" pos (call .this_type ctx pos)) <|
  choiceReply (markReply .primary_type "query" pos (call .type_query ctx pos)) <|
  choiceReply (markReply .primary_type "import" pos (call .import_type ctx pos)) <|
  choiceReply (markReply .primary_type "all" pos (call .jsdoc_all_type ctx pos)) <|
  choiceReply (markReply .primary_type "question" pos (call .jsdoc_question_type ctx pos)) <|
  choiceReply (markReply .primary_type "bang" pos (call .jsdoc_non_nullable_type ctx pos)) <|
  choiceReply (markReply .primary_type "jsdoc_function" pos (call .jsdoc_function_type ctx pos))
    (.fail .miss)

def primaryTypePredicate (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .primary_type "this_predicate" pos (primaryTypeThis src call ctx pos))
    (primaryTypeSuffix call ctx pos)

def primaryTypeReply (src : Source) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .primary_type "group" pos (call .parenthesized_type ctx pos)) <|
  choiceReply (markReply .primary_type "tuple" pos (call .tuple_type ctx pos)) <|
  choiceReply (markReply .primary_type "mapped" pos (call .mapped_type ctx pos)) <|
  choiceReply (markReply .primary_type "object" pos (call .type_literal ctx pos)) <|
  choiceReply (markReply .primary_type "literal" pos (call .literal_type ctx pos)) <|
  choiceReply (markReply .primary_type "template" pos (call .template_literal_type ctx pos)) <|
  choiceReply (markReply .primary_type "keyword" pos (call .keyword_type ctx pos))
    (primaryTypePredicate src call ctx pos)

variable {src : Source} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem active (label : Alternative .primary_type) (ctx : Context) :
    enabled _ label ctx = true := by
  have both : ∀ a ∈ Rule.primary_type.alts, a.modes = .both := by decide +kernel
  obtain ⟨entry, hm, he⟩ := List.mem_map.mp label.property
  exact List.any_eq_true.mpr ⟨entry, hm, by simp [he, both _ hm]⟩

private theorem eval_primaryTypeThis :
    eval (owner := .primary_type) src call ctx pos
      (.map Prod.snd (.seq (nextKind .kwThis) (.ref .type_predicate))) =
      primaryTypeThis src call ctx pos := by
  rw [eval, eval, nextKind, primaryTypeThis]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, hs]
  | ok t =>
    rw [peek_guard _ hs]
    by_cases hk : t.kind = .kwThis
    · simp only [hk, beq_self_eq_true, ↓reduceIte, eval_ref]
      cases call .type_predicate ctx pos <;> rfl
    · simp [hk]

private theorem assoc (a b c : Reply Node) :
    choiceReply (choiceReply a b) c = choiceReply a (choiceReply b c) := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem final_choice (off : extra .jsdoc_non_nullable_type = false) (rest : Reply Node) :
    choiceReply (markReply .primary_type "bang" pos
      (run (incremental extra) src d .jsdoc_non_nullable_type ctx pos)) rest =
      markReply .primary_type "bang" pos
        (run (incremental extra) src d .jsdoc_non_nullable_type ctx pos) := by
  rw [run, incremental_pending rfl off]
  cases d <;> rfl

theorem eval_primaryType (off : extra .jsdoc_non_nullable_type = false) :
    eval src (run (incremental extra) src d) ctx pos primaryType =
      primaryTypeReply src (run (incremental extra) src d) ctx pos := by
  simp only [primaryType, eval_choice, eval_tag, active, ↓reduceIte, eval_ref,
    primaryTypeReply, primaryTypePredicate, primaryTypeSuffix, assoc,
    final_choice off]
  erw [eval_primaryTypeThis]

theorem run_incremental_primary_type (d : Nat) (on : extra .primary_type = true)
    (off : extra .jsdoc_non_nullable_type = false) :
    run (incremental extra) src (d + 1) .primary_type ctx pos =
      primaryTypeReply src (run (incremental extra) src d) ctx pos := by
  rw [run, incremental_step (body := primaryType) on rfl]
  exact eval_primaryType (d := d) off

end Spec.TypeScript.Full
