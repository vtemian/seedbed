import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.RelationalAssertion
import Spec.TypeScript.Full.RelationalKeyword

namespace Spec.TypeScript.Full

open Initial

def relationalFirst : Infix .relational := ⟨⟨"less", by decide⟩, .less⟩

def relationalOthers : List (Infix .relational) :=
  [⟨⟨"greater", by decide⟩, .greater⟩, ⟨⟨"less_equal", by decide⟩, .lessEqual⟩,
   ⟨⟨"greater_equal", by decide⟩, .greaterEqual⟩]

def relationalOps (allowIn : Bool) : List (Infix .relational) :=
  (relationalFirst :: relationalOthers) ++ relationalKeywords allowIn

private def comparisons : Body .relational (Node → Node) :=
  .choice (.choice (binaryTails (.ref .shift) relationalFirst relationalOthers)
    (relationalInstanceof.tail (.ref .shift))) (relationalIn.tail (.ref .shift))

def relationalTail : Body .relational (Node → Node) :=
  .choice comparisons assertionSuffix

theorem relational_eq : relational =
    .foldLeft (fun left build => build left)
      (.tag ⟨"operand", by decide⟩ (.ref .shift)) relationalTail := rfl

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

private theorem plainToken {op : Infix .relational}
    (found : (relationalFirst :: relationalOthers).find? (fun x => t.kind == x.op.token) = some op) :
    op.op.escaped t = false := by
  have mem := List.mem_of_find?_eq_some found
  simp only [relationalOthers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rfl

private theorem eval_comparisons (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos comparisons =
      match (relationalOps ctx.flags.allowIn).find? (fun x => t.kind == x.op.token) with
      | none => .fail .miss
      | some op => comparisonResult ctx pos op t (call .shift ctx t.span.stop) := by
  rw [comparisons, Doc.eval_choice, Doc.eval_choice, eval_binaryTails (src := src) (ctx := ctx) (.ref .shift)
    relationalFirst relationalOthers rfl]
  simp only [Doc.eval_ref, binaryStep, hs, relationalOps, List.find?_append]
  cases found : (relationalFirst :: relationalOthers).find? (fun x => t.kind == x.op.token) with
  | none => exact eval_relationalKeywords (src := src) hs
  | some op =>
    change choiceReply (choiceReply (binaryRight ctx pos op t (call .shift ctx t.span.stop)) _) _ =
      comparisonResult ctx pos op t (call .shift ctx t.span.stop)
    rw [keep_comparison, keep_comparison, comparisonResult, plainToken found]
    rfl

theorem eval_relationalStep :
    Doc.eval src.entry src.bytes call ctx pos relationalTail =
      operatorStep src ctx call (relationalOps ctx.flags.allowIn)
        (call .shift ctx) pos := by
  rw [relationalTail, Doc.eval_choice, operatorStep]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [comparisons, Doc.eval_choice, Doc.eval_choice, eval_binaryTails (src := src) (ctx := ctx) (.ref .shift)
      relationalFirst relationalOthers rfl, binaryStep, hs]
    rfl
  | ok t =>
    rw [eval_comparisons (src := src) hs]
    dsimp only
    cases (relationalOps ctx.flags.allowIn).find? (fun x => t.kind == x.op.token) with
    | some op => exact keep_comparisonResult (ctx := ctx) (pos := pos) (t := t) op _ _
    | none => rw [eval_relationalAssertion (src := src) hs]; rfl

end Spec.TypeScript.Full
