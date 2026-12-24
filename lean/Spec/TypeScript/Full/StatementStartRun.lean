import Spec.TypeScript.Full.DeclarationStartRun
import Spec.TypeScript.Full.SelectionRun
import Spec.TypeScript.Full.ArrayItemsRun

namespace Spec.TypeScript.Full

open Initial

def modifierPair (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok word =>
    if statementModifier word.kind then
      match scan src word.span.stop .normal ctx.mode with
      | .error _ => false
      | .ok next => !next.precedingLineBreak && propertyWord next
    else false

def statementAllowed (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  if modifierPair src ctx pos then declarationAhead src ctx pos else true

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem modifierProperty (k : TokenKind) (h : statementModifier k = true) :
    NameRole.property.accepts k = true := by
  cases k <;> first | contradiction | decide +kernel

private theorem eval_statementListStart :
    eval src call ctx pos statementListStart = declarationCheck pos (statementAllowed src ctx pos) := by
  rw [statementListStart, eval_choice, eval_negative, eval_declarationStart, statementAllowed,
    modifierPair, eval, eval, eval]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok word =>
    cases hk : statementModifier word.kind with
    | false =>
      by_cases accept : NameRole.property.accepts word.kind = true
      · simp [accept, NameRole.accepts_ne_eof accept, jsxEscape, hk,
          choiceReply, negativeReply, declarationCheck]
      · simp [accept, hk, choiceReply, negativeReply, declarationCheck]
    | true =>
      have accept := modifierProperty _ hk
      cases hn : scan src word.span.stop .normal ctx.mode with
      | error => simp [eval, hk, hn, accept, NameRole.accepts_ne_eof accept, jsxEscape,
          negativeReply, choiceReply, declarationCheck]
      | ok next =>
        cases h : (!next.precedingLineBreak && propertyWord next) <;>
          simp [eval, hk, hn, accept, NameRole.accepts_ne_eof accept, jsxEscape, h,
            negativeReply, choiceReply, declarationCheck]

theorem run_incremental_statement_list_item (d : Nat) (on : extra .statement_list_item = true) :
    run (incremental extra) src (d + 1) .statement_list_item ctx pos =
      if statementAllowed src ctx pos then
        markReply .statement_list_item "statement" pos (run (incremental extra) src d .statement ctx pos)
      else .fail .miss := by
  rw [run, incremental_step (body := statementListItem) on rfl]
  change eval src (run (incremental extra) src d) ctx pos statementListItem = _
  rw [statementListItem,
    eval_tag, ite_eq_left (by rfl), eval_map, eval_seq, eval_statementListStart]
  cases statementAllowed src ctx pos
  · rfl
  simp only [declarationCheck, ↓reduceIte, bindReply_pure, eval_ref]
  cases run (incremental extra) src d .statement ctx pos <;>
    simp [bindReply, Derivation.append]

theorem run_incremental_declaration_pending (d : Nat) (on : extra .declaration = true)
    (off : extra .exported_declaration = false) :
    run (incremental extra) src (d + 1) .declaration ctx pos =
      if declarationAhead src ctx pos then
        markReply .declaration "statement" pos (run (incremental extra) src d .exported_declaration ctx pos)
      else .fail .miss := by
  rw [run, incremental_step (body := declaration) on rfl]
  change eval src (run (incremental extra) src d) ctx pos declaration = _
  rw [declaration, eval_tag,
    ite_eq_left (by rfl), eval_map, eval_seq, eval_declarationStart]
  cases declarationAhead src ctx pos
  · rfl
  simp only [declarationCheck, ↓reduceIte, bindReply_pure, eval_choice, eval_ref]
  rw [run, incremental_pending rfl off]
  cases d <;> rfl

end Spec.TypeScript.Full
