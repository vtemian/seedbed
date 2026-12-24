import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

def Read.modifierPair (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok word =>
    if statementModifier word.kind then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal with
      | .error _ => false
      | .ok next => !next.precedingLineBreak && propertyWord next
    else false

def statementAllowed (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  if Read.modifierPair src ctx pos then declarationAhead src ctx pos else true

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem modifierProperty (k : TokenKind) (h : statementModifier k = true) :
    NameRole.property.accepts k = true := by
  cases k <;> first | contradiction | decide +kernel

private theorem eval_statementListStart :
    Doc.eval src.entry src.bytes call ctx pos statementListStart = declarationCheck pos (statementAllowed src ctx pos) := by
  rw [statementListStart, Doc.eval_choice, Doc.eval_negative, eval_declarationStart (src := src), statementAllowed,
    Read.modifierPair, Doc.eval, Doc.eval, Doc.eval]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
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
      cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal with
      | error => simp [Doc.eval, hk, hn, accept, NameRole.accepts_ne_eof accept, jsxEscape,
          negativeReply, choiceReply, declarationCheck]
      | ok next =>
        cases h : (!next.precedingLineBreak && propertyWord next) <;>
          simp [Doc.eval, hk, hn, accept, NameRole.accepts_ne_eof accept, jsxEscape, h,
            negativeReply, choiceReply, declarationCheck]

theorem run_incremental_statement_list_item (d : Nat) (on : extra .statement_list_item = true) :
    Read.run (incremental extra) src (d + 1) .statement_list_item ctx pos =
      if statementAllowed src ctx pos then
        markReply .statement_list_item "statement" pos (Read.run (incremental extra) src d .statement ctx pos)
      else .fail .miss := by
  rw [Read.incremental_step (body := statementListItem) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos statementListItem = _
  rw [statementListItem,
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_map, Doc.eval_seq, eval_statementListStart (src := src)]
  cases statementAllowed src ctx pos
  · rfl
  simp only [declarationCheck, ↓reduceIte, bindReply_pure, Doc.eval_ref]
  cases Read.run (incremental extra) src d .statement ctx pos <;>
    simp [bindReply, Derivation.append]

theorem run_incremental_declaration_pending (d : Nat) (on : extra .declaration = true)
    (off : extra .exported_declaration = false) :
    Read.run (incremental extra) src (d + 1) .declaration ctx pos =
      if declarationAhead src ctx pos then
        markReply .declaration "statement" pos (Read.run (incremental extra) src d .exported_declaration ctx pos)
      else .fail .miss := by
  rw [Read.incremental_step (body := declaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos declaration = _
  rw [declaration, Doc.eval_tag,
    ite_eq_left (by rfl), Doc.eval_map, Doc.eval_seq, eval_declarationStart (src := src)]
  cases declarationAhead src ctx pos
  · rfl
  simp only [declarationCheck, ↓reduceIte, bindReply_pure, Doc.eval_choice, Doc.eval_ref]
  rw [Read.incremental_pending rfl off]
  cases d <;> rfl

end Spec.TypeScript.Full
