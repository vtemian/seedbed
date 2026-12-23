import Spec.TypeScript.Full.HeritageWord
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def heritageLabel (isExtends : Bool) : Alternative .heritage_clause :=
  if isExtends then ⟨"extends", by decide⟩ else ⟨"implements", by decide⟩

def heritageFinish (isExtends : Bool) (_ : Source) (ctx : Context)
    (start : Nat) (items : Items Node) : Reply Node :=
  .hit (Node.inContext ctx ⟨start, items.span.stop⟩ .heritageClause
    (.token (heritageWord isExtends) (heritageWord_mem isExtends) (.many items .nil)))
    items.span.stop {}

def heritagePartReply (src : Source) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) (isExtends : Bool) : Reply Node :=
  markReply .heritage_clause (heritageLabel isExtends).val pos
    (bindReply (importWord src ctx pos (heritageWord isExtends)) fun kw p =>
      commaCollect src ctx (emptyArrayItems p) read (heritageFinish isExtends src ctx kw.span.start))

def heritageClauseReply (src : Source) (ctx : Context) (pos : Nat) (read : Nat → Reply Node) :
    Reply Node :=
  choiceReply (heritagePartReply src ctx pos read true) (heritagePartReply src ctx pos read false)

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {extra : Rule → Bool} {read : Nat → Reply Node} {isExtends : Bool}

theorem heritageCollect_committed :
    commaCollect src ctx (emptyArrayItems pos) read (heritageFinish isExtends src ctx start) ≠
      .fail .miss := by
  unfold commaCollect
  cases h : commaItemsTail src ctx (emptyArrayItems pos) read with
  | fail why => cases why <;> first | exact False.elim (commaItemsTail_committed h) | simp [bindReply]
  | hit => simp [bindReply, heritageFinish]

private theorem heritageCollect_eq (isExtends : Bool) (start : Nat) (read : Nat → Reply Node) :
    bindReply (commaItemsTail src ctx (emptyArrayItems pos) read)
      (fun bases q => .hit (Node.inContext ctx ⟨start, bases.span.stop⟩ .heritageClause
        (.token (heritageWord isExtends) (heritageWord_mem isExtends) (.many bases .nil))) q {}) =
      commaCollect src ctx (emptyArrayItems pos) read (heritageFinish isExtends src ctx start) := by
  unfold commaCollect
  cases h : commaItemsTail src ctx (emptyArrayItems pos) read with
  | fail => rfl
  | hit value q tr =>
    have eq : value.span.stop = q := congrArg Span.stop (commaItemsTail_span h)
    simp only [bindReply, heritageFinish, eq]

theorem eval_heritagePart (isExtends : Bool) :
    eval src call ctx pos (heritagePart (heritageLabel isExtends)
        (heritageWord isExtends) (heritageWord_mem isExtends)) =
      heritagePartReply src ctx pos (call .heritage_element ctx) isExtends := by
  have ne : heritageWord isExtends ≠ .eof := by cases isExtends <;> decide
  have on : enabled _ (heritageLabel isExtends) ctx = true := by cases isExtends <;> rfl
  simp only [heritagePart, eval_tag, ite_eq_left on, eval_importMap, eval_seq, eval_importWord ne,
    eval_commaItemsTail (ctx := ctx) (outer := ctx) _ rfl, eval_ref, bindReply_assoc,
    bindReply_pure, heritageCollect_eq, heritagePartReply]

theorem run_incremental_heritage_clause (d : Nat) (on : extra .heritage_clause = true) :
    run (incremental extra) src (d + 1) .heritage_clause ctx pos =
      heritageClauseReply src ctx pos (run (incremental extra) src d .heritage_element ctx) := by
  rw [run, incremental_step (body := heritageClause) on rfl]
  let read := run (incremental extra) src d
  change eval src read ctx pos heritageClause = _
  rw [heritageClause, eval_choice, heritageClauseReply,
    ← eval_heritagePart (call := read) true, ← eval_heritagePart (call := read) false] <;> rfl

end Spec.TypeScript.Full
