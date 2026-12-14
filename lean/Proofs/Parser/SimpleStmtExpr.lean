import Proofs.Parser.SimpleStmtAlts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agree_err_q {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop} {e : error.ParseError}
    (h : Agree F f Q L (.Err e)) : Agree F f Q' L (.Err e) := by
  cases e <;> exact h

theorem expr_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (hfit : SeedsFit .star_expressions seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .star_expressions expression.parse_star_expressions y) :
    AltSpec st toks src seeds pos statement.expression_statement y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .star_expressions)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .simple_stmt pos.val nodes (.alt 2 t) hit) := by
  intro s hg hml hm hms
  unfold statement.expression_statement
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .star_expressions)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .star_expressions).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n .star_expressions)
  have hA0 := agree_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ∃ v, t = .seq [.val (.node v)] ∧ Means (viewOf s1) hit.value v)
    (agree_of_agrees (agrees_fuel_le st _ _ .star_expressions _ _ hf _ g6)
      (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv], hmv⟩)
  rw [← hF] at hA0
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, trivial, agree_err_q hA0⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA0⟩
    | some value =>
      simp only []
      obtain ⟨t, hev, v, htv, hmv⟩ := hA0
      subst htv
      obtain ⟨g31, g32, g33⟩ := g3
      step with finish_extra toks s1 (.Stmt (.Expr value.value)) pos value.«end» g1 hr hp g32
        (fun _ => g4.2) as ⟨r4, s4, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, range, hn, hsp⟩
      · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
      · have hsub : (viewOf s1).Sub (viewOf s4) := f2.2
        refine ⟨f1, g2.trans f2, ⟨g31, g32, by rw [viewOf_nodes hn]; simp [hid]⟩, g4,
          ⟨by rw [f3]; exact MemoCorrect.grow g5 hsub, by rw [f3]; exact g7⟩,
          .seq [.val (.node v)], hev, ⟨.expr v (Spec.extra (specToks toks) pos.val value.«end».val),
            (simple_stmt_actions st _ pos.val _).1 v, ?_⟩⟩
        rw [← hsp, hn]
        exact expr_means (viewOf s1) id value.value range v hid hmv

end seedbed_python.parser
