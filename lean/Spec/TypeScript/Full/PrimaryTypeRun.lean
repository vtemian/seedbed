import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.Full.PrimaryReferenceRun

namespace Spec.TypeScript.Full

open Initial

def primaryTypeThis (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .kwThis then call .type_predicate ctx pos else .fail .miss

def primaryTypeSuffix (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .primary_type "asserts" pos (call .asserts_predicate ctx pos)) <|
  choiceReply (markReply .primary_type "this" pos (call .this_type ctx pos)) <|
  choiceReply (markReply .primary_type "query" pos (call .type_query ctx pos)) <|
  choiceReply (markReply .primary_type "import" pos (call .import_type ctx pos)) <|
  choiceReply (markReply .primary_type "all" pos (call .jsdoc_all_type ctx pos)) <|
  choiceReply (markReply .primary_type "question" pos (call .jsdoc_question_type ctx pos)) <|
  choiceReply (markReply .primary_type "bang" pos (call .jsdoc_non_nullable_type ctx pos)) <|
  choiceReply (markReply .primary_type "jsdoc_function" pos (call .jsdoc_function_type ctx pos))
    (primaryReferenceReply src ctx pos call)

def primaryTypePredicate (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .primary_type "this_predicate" pos (primaryTypeThis src call ctx pos))
    (primaryTypeSuffix src call ctx pos)

def primaryTypeReply (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat) : Reply Node :=
  choiceReply (markReply .primary_type "group" pos (call .parenthesized_type ctx pos)) <|
  choiceReply (markReply .primary_type "tuple" pos (call .tuple_type ctx pos)) <|
  choiceReply (markReply .primary_type "mapped" pos (call .mapped_type ctx pos)) <|
  choiceReply (markReply .primary_type "object" pos (call .type_literal ctx pos)) <|
  choiceReply (markReply .primary_type "literal" pos (call .literal_type ctx pos)) <|
  choiceReply (markReply .primary_type "template" pos (call .template_literal_type ctx pos)) <|
  choiceReply (markReply .primary_type "keyword" pos (call .keyword_type ctx pos))
    (primaryTypePredicate src call ctx pos)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem active (label : Alternative .primary_type) (ctx : Context) :
    enabled _ label ctx = true := by
  have both : ∀ a ∈ Rule.primary_type.alts, a.modes = .both := by decide +kernel
  obtain ⟨entry, hm, he⟩ := List.mem_map.mp label.property
  exact List.any_eq_true.mpr ⟨entry, hm, by simp [he, both _ hm]⟩

private theorem eval_primaryTypeThis :
    Doc.eval (owner := .primary_type) src.entry src.bytes call ctx pos
      (.map Prod.snd (.seq (nextKind .kwThis) (.ref .type_predicate))) =
      primaryTypeThis src call ctx pos := by
  rw [Doc.eval, Doc.eval, nextKind, primaryTypeThis]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, hs]
  | ok t =>
    rw [Doc.peek_guard _ hs]
    by_cases hk : t.kind = .kwThis
    · simp only [hk, beq_self_eq_true, ↓reduceIte, Doc.eval_ref]
      cases call .type_predicate ctx pos <;> rfl
    · simp [hk]

private theorem assoc (a b c : Reply Node) :
    choiceReply (choiceReply a b) c = choiceReply a (choiceReply b c) := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem eval_primaryType :
    Doc.eval src.entry src.bytes call ctx pos primaryType = primaryTypeReply src call ctx pos := by
  simp only [primaryType, Doc.eval_choice, Doc.eval_tag, active, ↓reduceIte, Doc.eval_ref,
    primaryTypeReply, primaryTypePredicate, primaryTypeSuffix, primaryReferenceReply, assoc,
    eval_primaryRecovery (src := src)]
  erw [eval_primaryTypeThis (src := src), eval_primaryOrdinary (src := src)]

theorem run_incremental_primary_type (d : Nat) (on : extra .primary_type = true) :
    Read.run (incremental extra) src (d + 1) .primary_type ctx pos =
      primaryTypeReply src (Read.run (incremental extra) src d) ctx pos := by
  rw [Read.incremental_step (body := primaryType) on rfl (by decide), Read.eval]
  exact eval_primaryType (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
