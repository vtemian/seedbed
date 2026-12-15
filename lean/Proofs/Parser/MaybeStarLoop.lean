import Proofs.Parser.SimpleStmts3
import Proofs.Parser.StarPattern
import Proofs.Parser.MaybeStarPattern
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem maybe_star_loop_unfold (src : Slice U8) (s : Parser) (y : Usize) (q : Sequence) :
    pattern.repeat_maybe_star_pattern_loop src s y q = (do
      let (r, state1) ← tokThen .Comma pattern.parse_maybe_star_pattern src s q.«end» y
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | none => ok (core.result.Result.Ok q, state1)
        | some hit =>
          if hit.«end» > q.«end»
          then
            let v ← alloc.vec.Vec.push q.items hit.value
            pattern.repeat_maybe_star_pattern_loop src state1 y { items := v, «end» := hit.«end» }
          else ok (core.result.Result.Ok q, state1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Sequence (core.convert.FromSame error.ParseError) residual
        ok (r1, state1)) := by
  rw [pattern.repeat_maybe_star_pattern_loop]
  unfold tokThen
  simp only [Std.bind_assoc]
  congr 1
  funext b
  cases b with
  | false => simp [no_match, core.result.Result.Insts.CoreOpsTry.branch]
  | true => simp; rfl

theorem maybe_star_loop_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e (tokThen .Comma pattern.parse_maybe_star_pattern) y
        (fun n => cx st (specSrc src) (specToks toks) e.val n (preAlt .Comma .maybe_star_pattern))
        f (SepQ e.val)) :
    ∀ (n : Nat) (s : Parser) (q : Sequence) (acc : List (Spec.PTree Spec.Value)),
      toks.val.length - q.«end».val < n → pos0.val ≤ q.«end».val → SeqOk toks q →
      SolidEnd toks q.«end».val → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      pattern.repeat_maybe_star_pattern_loop src s y q ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ RepPost st toks src seeds .Comma .maybe_star_pattern f q acc s' r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s q acc hn
    exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s q acc hn hpe hq hse hgd hml hm hms
    rw [maybe_star_loop_unfold]
    step with hI q.«end» hpe s hgd hml hm hms as ⟨r1, s1, h1⟩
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
        exact iterAns_fail (StepF st src toks .Comma .maybe_star_pattern) a6
      | some hit =>
        simp only []
        obtain ⟨t, hev, v, htv, hmv⟩ := a6
        obtain ⟨h1, h2, h3⟩ := a3
        subst htv
        have hev' : Eventually (fun n => StepF st src toks .Comma .maybe_star_pattern n q.«end».val) (.ok _ hit.«end».val) := hev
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
            exact iterNone_next _ (cx_mono st (specSrc src) (specToks toks) q.«end».val (preAlt .Comma .maybe_star_pattern)) hev' hgt' c
          | .Err .TooLarge, c => exact c
        · rename_i hle
          step*
          refine ⟨a1, a2, ⟨hq1, hq2⟩, Nat.le_refl _, hse, a5.1, a5.2, [], [], by simp, fun h => absurd rfl h, .nil, ?_⟩
          rw [List.append_nil]
          exact iterAns_noprog (StepF st src toks .Comma .maybe_star_pattern) hev' (by scalar_tac)


theorem maybe_star_gather_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (pos0 : Usize)
    (hI : ∀ e : Usize, pos0.val ≤ e.val →
      AltSpec st toks src seeds e (tokThen .Comma pattern.parse_maybe_star_pattern) y
        (fun n => cx st (specSrc src) (specToks toks) e.val n (preAlt .Comma .maybe_star_pattern))
        f (SepQ e.val))
    (s : Parser) (first : Hit tree.NodeId) (t0 : Spec.PTree Spec.Value) (items0 : alloc.vec.Vec tree.NodeId)
    (hi0 : items0.val = [first.value]) (hpe : pos0.val ≤ first.«end».val)
    (hq : first.«end».val ≤ toks.val.length) (hse : SolidEnd toks first.«end».val) (hgd : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    pattern.repeat_maybe_star_pattern src s y ⟨items0, first.«end»⟩ ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ GPost st toks src seeds .Comma .maybe_star_pattern f first t0 s' r ⦄ := by
  unfold pattern.repeat_maybe_star_pattern
  refine WP.spec_mono (maybe_star_loop_step st toks src seeds hr y f pos0 hI (toks.val.length - first.«end».val + 1)
    s ⟨items0, first.«end»⟩ [] (by simp only []; scalar_tac) hpe
    (by unfold SeqOk; simp only [hi0]; exact ⟨hq, by simp⟩) hse hgd hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3⟩
  refine ⟨a1, a2, ?_⟩
  match r, a3 with
  | .Ok q', ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ =>
    simp only [] at c1 c2 c3 c6 c8 c9
    refine ⟨c1, c2, c3, c4, c5, ids, acc', ?_, c9, c7, ?_⟩
    · rw [c6, hi0]; rfl
    · simp only [List.nil_append] at c8
      exact giterAns_of_iterAns st src toks .Comma .maybe_star_pattern _ _ t0 acc' _ c8
  | .Err (.InvalidSyntax _), c => exact giterAns_of_error st src toks .Comma .maybe_star_pattern _ _ t0 c
  | .Err (.TooDeep _), c => exact giterNone_of_none st src toks .Comma .maybe_star_pattern _ _ t0 c
  | .Err .TooLarge, c => exact c

theorem sq_comma_pattern (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (acc : List (Spec.PTree Spec.Value)) (e : Nat) :
    SQ st src toks n [.opt (.tok .Comma)] acc e =
      if Spec.kindAt toks e = some .Comma
      then some (.ok (.seq (acc ++ [.opt (some (.tok e))])) (e + 1))
      else some (.ok (.seq (acc ++ [.opt none])) e) := by
  by_cases h1 : Spec.kindAt toks e = some .Comma
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, h1]
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, h1]

end seedbed_python.parser
