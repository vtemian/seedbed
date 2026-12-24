import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.BlockEval
import Spec.TypeScript.Full.StatementListEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {items : Items Node}

theorem clauseEnd_iff (kind : TokenKind) :
    clauseEnd kind = true ↔ kind = .kwCase ∨ kind = .kwDefault ∨ kind = .rightBrace := by
  cases kind <;> simp [clauseEnd]

theorem clauseStatements_hit {r : Rule} {d : Nat}
    (hit : eval src (run grammar src (d + 1)) ctx pos (clauseStatements (r := r)) =
      .hit items stop tr) :
    run grammar src (d + 1) .statement_list ctx pos = .hit items stop tr ∧
      items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ pos + items.values.length ≤ stop ∧
      run grammar src d .statement_list_item ctx stop = .fail .miss ∧
      ∃ next, scan src stop .normal ctx.mode = .ok next ∧
        (next.kind = .kwCase ∨ next.kind = .kwDefault ∨ next.kind = .rightBrace) := by
  obtain ⟨⟨_, next⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨q, first, _, hl, hv, rfl⟩ := eval_seq_hit.mp hp
  rw [eval_ref] at hl
  have list : eval src (run grammar src d) ctx pos statementList = .hit items q first := hl
  obtain ⟨span, trailing, bound, miss, _⟩ := statementList_hit list
  obtain ⟨hn, valid⟩ := eval_validate_hit.mp hv
  obtain ⟨hs, rfl, rfl⟩ := peek_hit_iff.mp hn
  refine ⟨by simpa [Derivation.append] using hl, span, trailing, bound, miss, next, hs, ?_⟩
  apply (clauseEnd_iff _).mp
  split at valid
  · assumption
  · contradiction

private theorem clauseChoice_miss {a b : Reply Node} (miss : choiceReply a b = .fail .miss) :
    a = .fail .miss ∧ b = .fail .miss := by
  cases a with
  | hit => simp [choiceReply] at miss
  | fail why => cases why <;> simp [choiceReply] at miss <;> exact ⟨rfl, miss⟩

theorem caseItems_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos caseItems = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ items.trailingComma = false ∧ pos + items.values.length ≤ stop ∧
      call .case_clause ctx stop = .fail .miss ∧ call .default_clause ctx stop = .fail .miss := by
  obtain ⟨⟨_, values, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, ha, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, _, _, hs, hb, rfl⟩ := Doc.eval_seq_hit.mp hr
  rw [Doc.eval_here] at ha hb
  cases ha
  cases hb
  obtain ⟨_, steps⟩ := Doc.eval_many_hit.mp hs
  refine ⟨rfl, rfl, steps.bounds, ?_⟩
  have miss := steps.last_miss
  simp only [Doc.eval_choice, Doc.eval_ref] at miss
  exact clauseChoice_miss miss

theorem caseBlock_hit {src : Read.Input} {value : Node} (hit : Doc.eval src.entry src.bytes call ctx pos caseBlock = .hit value stop tr) :
    ∃ left clauses q right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBrace ∧
      Doc.eval src.entry src.bytes call ctx left.span.stop caseItems = .hit clauses q inner ∧
      clauses.span = ⟨left.span.stop, q⟩ ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightBrace ∧
      stop = right.span.stop ∧
      value = Node.inContext ctx ⟨left.span.start, stop⟩ .caseBlock (.many clauses .nil) ∧
      value.children = clauses.values ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.case_block, "braces", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, q, _, inner, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
  exact ⟨e.left, e.value, q, e.right, inner, hs, hk, hi, (caseItems_hit hi).1, ht, hu, rfl, rfl,
    by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

end Spec.TypeScript.Full
