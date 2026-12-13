import Proofs.Parser.CompForIfClauses
import Proofs.Parser.Repeat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def ifLoopBody (src : Slice U8) (s : Parser) (y : Usize) (q : Sequence) :=
  do
  let (r, state1) ← tokThen token.TokenKind.KwIf expression.parse_disjunction src s q.«end» y
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => ok (core.result.Result.Ok q, state1)
    | some hit =>
      if hit.«end» > q.«end»
      then
        let v ← alloc.vec.Vec.push q.items hit.value
        comprehension.repeat_if_condition_loop src state1 y { items := v, «end» := hit.«end» }
      else ok (core.result.Result.Ok q, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Sequence (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem ok_exists_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v := by
  cases m with
  | ret v => exact ⟨v, rfl⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem if_loop_eq (src : Slice U8) (s : Parser) (y : Usize) (q : Sequence)
    (hq1 : q.«end».val + 1 ≤ Usize.max) :
    comprehension.repeat_if_condition_loop src s y q = ifLoopBody src s y q := by
  rw [comprehension.repeat_if_condition_loop]
  unfold ifLoopBody tokThen
  obtain ⟨b, hb⟩ := ok_exists_of_spec (at_kind_spec s q.«end» token.TokenKind.KwIf
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]))
  obtain ⟨i, hi⟩ : ∃ i, q.«end» + 1#usize = ok i :=
    ok_exists_of_spec (m := q.«end» + 1#usize) (p := fun _ => True) (by step*)
  rw [hb]
  cases b
  · simp [no_match, core.result.Result.Insts.CoreOpsTry.branch]
  · simp only [bind_ok, hi, ↓reduceIte]
    rfl

theorem repeat_if_loop_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e (tokThen token.TokenKind.KwIf expression.parse_disjunction) y
        (fun n => cx st (specSrc src) (specToks toks) e.val n (preAlt token.TokenKind.KwIf Spec.Rule.disjunction))
        f (SepQ e.val)) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → SeqOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      comprehension.repeat_if_condition_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPost st toks src seeds token.TokenKind.KwIf Spec.Rule.disjunction f q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hq hse hgd hml hm hms
    rw [if_loop_eq src s y q (by have := hr.2; have := hq.1; scalar_tac)]
    unfold ifLoopBody
    step with hI q.«end» hpe s hgd hml hm hms as ⟨rp, h1⟩
    obtain ⟨r1, s1⟩ := rp
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y' => exact nomatch y'
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        subst_vars
        refine ⟨a1, a2, ?_⟩
        cases e with
        | InvalidSyntax o => exact iterAns_error _ a6
        | TooDeep o => exact iterNone_here _ a6
        | TooLarge => exact a6
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        refine ⟨a1, a2, hq, Nat.le_refl _, hse, a5.1, a5.2, [], [], by simp, fun h => absurd rfl h, .nil, ?_⟩
        rw [List.append_nil]
        exact iterAns_fail (StepF st src toks token.TokenKind.KwIf Spec.Rule.disjunction) a6
      | some hit =>
        simp only []
        obtain ⟨t, hev, v, htv, hmv⟩ := a6
        obtain ⟨h1, h2, h3⟩ := a3
        subst htv
        have hev' : Eventually (fun n => StepF st src toks token.TokenKind.KwIf Spec.Rule.disjunction n q.«end».val) (.ok _ hit.«end».val) := hev
        obtain ⟨hq1, hq2⟩ := hq
        have hr2 := hr.2
        split
        · rename_i hgt
          have hgt' : q.«end».val < hit.«end».val := by scalar_tac
          step as ⟨items1, hitems1⟩
          step with ih s1 ⟨items1, hit.«end»⟩ (acc ++ [.seq [.tok q.«end».val, .val (.node v)]])
            (by simp only []; scalar_tac) (by simp only []; scalar_tac)
            (by unfold SeqOk; simp only [hitems1, List.length_append, List.length_singleton]; exact ⟨h2, by scalar_tac⟩)
            (by unfold SolidEnd; exact a4) a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r3, s3, f1, f2, f3⟩
          refine ⟨f1, a2.trans f2, ?_⟩
          have hmv3 : Means (viewOf s3) hit.value v := hmv.grow f2.2
          match r3, f3 with
          | .Ok q3, ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ =>
            refine ⟨c1, by simp only [] at c2; scalar_tac, c3, c4, c5, hit.value :: ids,
              .seq [.tok q.«end».val, .val (.node v)] :: acc', ?_, fun _ => by simp only [] at c2; scalar_tac, .cons hmv3 c7, ?_⟩
            · simp only [] at c6
              rw [c6, hitems1]
              simp
            · have e : acc ++ [Spec.PTree.seq [.tok q.«end».val, .val (.node v)]] ++ acc' =
                  acc ++ Spec.PTree.seq [.tok q.«end».val, .val (.node v)] :: acc' := by simp
              rw [e] at c8
              exact iterAns_next _ hev' hgt' h2 c8
          | .Err (.InvalidSyntax _), c => exact iterAns_next _ hev' hgt' h2 c
          | .Err (.TooDeep _), c =>
            exact iterNone_next _ (cx_mono st (specSrc src) (specToks toks) q.«end».val (preAlt token.TokenKind.KwIf Spec.Rule.disjunction)) hev' hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, hse, a5.1, a5.2, [], [], by simp, fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepF st src toks token.TokenKind.KwIf Spec.Rule.disjunction) hev' (by scalar_tac)


end seedbed_python.parser
