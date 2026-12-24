import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

def heritagePartReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) (isExtends : Bool) : Reply Node :=
  markReply .heritage_clause (heritageLabel isExtends).val pos
    (bindReply (importWord src ctx pos (heritageWord isExtends)) fun kw p =>
      commaCollect src ctx (emptyArrayItems p) read (heritageFinish isExtends src ctx kw.span.start))

def heritageClauseReply (src : Read.Input) (ctx : Context) (pos : Nat) (read : Nat → Reply Node) :
    Reply Node :=
  choiceReply (heritagePartReply src ctx pos read true) (heritagePartReply src ctx pos read false)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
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
    Doc.eval src.entry src.bytes call ctx pos (heritagePart (heritageLabel isExtends)
        (heritageWord isExtends) (heritageWord_mem isExtends)) =
      heritagePartReply src ctx pos (call .heritage_element ctx) isExtends := by
  have ne : heritageWord isExtends ≠ .eof := by cases isExtends <;> decide
  have on : enabled _ (heritageLabel isExtends) ctx = true := by cases isExtends <;> rfl
  simp only [heritagePart, Doc.eval_tag, ite_eq_left on, Doc.eval_importMap, Doc.eval_seq, eval_importWord (src := src) ne,
    eval_commaItemsTail (src := src) (ctx := ctx) (outer := ctx) _ rfl, Doc.eval_ref, bindReply_assoc,
    bindReply_pure, heritageCollect_eq, heritagePartReply]

theorem run_incremental_heritage_clause (d : Nat) (on : extra .heritage_clause = true) :
    Read.run (incremental extra) src (d + 1) .heritage_clause ctx pos =
      heritageClauseReply src ctx pos (Read.run (incremental extra) src d .heritage_element ctx) := by
  rw [Read.incremental_step (body := heritageClause) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos heritageClause = _
  rw [heritageClause, Doc.eval_choice, heritageClauseReply,
    ← eval_heritagePart (src := src) (call := read) true, ← eval_heritagePart (src := src) (call := read) false] <;> rfl

end Spec.TypeScript.Full
