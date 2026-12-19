import Proofs.Parser.Total
import Proofs.Parser.StatementBatch
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

macro "close_loop" : tactic => `(tactic| first
  | close_list
  | (simp_all [HitList, HitEnd, unbranch, SeqOk]; done)
  | (simp_all [HitList, HitEnd, unbranch, SeqOk]; scalar_tac)
  | (simp_all [HitList, HitEnd, unbranch, SeqOk]; and_intros <;> scalar_tac)
  | (refine ⟨by assumption, by grow_chain, ?_⟩
     intro q' hq'
     simp_all [HitList, HitEnd, unbranch, SeqOk]
     and_intros <;> scalar_tac))

@[step]
theorem simple_stmts_single_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    simpleStmtsSingle src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitList toks pos r ⦄ := by
  unfold simpleStmtsSingle
  auto_list

@[step]
theorem simple_stmts_gathered_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hp : pos.val ≤ toks.val.length) :
    simpleStmtsGathered src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitList toks pos r ⦄ := by
  unfold simpleStmtsGathered statement.simple_stmts_gathered
  auto_list

@[step]
theorem parse_simple_stmts_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    statement.parse_simple_stmts src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitList toks pos r ⦄ := by
  rw [parse_simple_stmts_eq]
  unfold viaDescendL simpleStmtsBody statement.simple_stmts_gathered
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_list
  | Err e => auto_list

end seedbed_python.parser
