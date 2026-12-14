import Proofs.Parser.TstringWhole
import Proofs.Parser.TstringMiddleLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem kind_tstart (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.TstringStart.read_discriminant ↔ k = .TstringStart := by
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem kind_tend (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.TstringEnd.read_discriminant ↔ k = .TstringEnd := by
  cases k <;> simp [token.TokenKind.read_discriminant]

def tstringBody : RuleFn := fun source state pos val => do
  let b ← parser.at state pos token.TokenKind.TstringStart
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ←
      string.repeat_tstring_middle source state val { items := (alloc.vec.Vec.new tree.NodeId), «end» := i }
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b1 ← parser.at state1 val1.«end» token.TokenKind.TstringEnd
      if b1
      then tstringTail source state1 pos val1
      else
        let r2 ← parser.no_match tree.NodeId
        ok (r2, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← parser.no_match tree.NodeId
    ok (r1, state)

theorem tstring_raw_eq : string.tstring_raw = tstringBody := by
  funext src s pos x
  unfold string.tstring_raw tstringBody tstringTail
  rfl

theorem parse_tstring_eq : string.parse_tstring = viaDescend (memoBody .Tstring) := by
  funext src s pos x
  unfold string.parse_tstring viaDescend memoBody
  rfl

theorem tstring_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Tstring = string.tstring_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem tstring_body (st : Spec.Stubs) : (Spec.grammar st).body .tstring =
    .choice ([] ++ [tstringAlt]) := rfl

theorem tstring_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .tstring = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem tstring_alt (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .tstring seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hP : RuleSpec st toks src .tstring_middle string.parse_tstring_middle x) :
    AltSpec st toks src seeds pos tstringBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n tstringAlt) f
      (TstrQ st src toks pos) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold tstringBody
  step with at_kind_spec s pos .TstringStart kind_tstart as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .TstringStart ht hlt hkk
    have hpl : pos.val < toks.val.length := by rw [← ht]; exact hlt
    step as ⟨i1, hi1⟩
    have hnext := next_lt_at he ht hlt hkk (by simp)
    unfold string.repeat_tstring_middle
    step with repeat_tstring_middle_loop_step st toks src seeds hr he x f i1 hf
      (fun e he' => SeedsFit.later hfit (by scalar_tac)) hP (toks.val.length - i1.val + 1) s
      ⟨alloc.vec.Vec.new tree.NodeId, i1⟩ [] (by simp only []; scalar_tac) (Nat.le_refl _)
      (by rw [hi1]; exact hnext)
      (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r1, s1, g1, g2, g3⟩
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
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        cases e with
        | InvalidSyntax o =>
          simp only [RepPostN, hi1] at g3
          exact lift_tok_ev st _ _ _ _ _ _ hk' (starR_error st _ _ _ _ _ _ g3)
        | TooDeep o =>
          simp only [RepPostN, hi1] at g3
          show SQ st _ _ f (.tok .TstringStart :: [.star (.ref .tstring_middle), .tok .TstringEnd]) [] pos.val = none
          rw [SQ_tok]
          simp only [hk', ↓reduceIte]
          exact starR_none st _ _ _ _ _ _ _ g3
        | TooLarge => exact g3
    | Continue q =>
      simp only [unbranch] at hcf
      subst hcf
      obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
      simp only [] at c1 c2 c3 c6 c8 c9 c10
      have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
      rw [hnew, List.nil_append] at c6
      simp only [List.nil_append] at c10
      have hmeans := c7.meansAll
      rw [← c6] at hmeans
      rw [hi1] at c10
      have hs1 := g1.1
      step with at_kind_spec s1 q.«end» .TstringEnd kind_tend as ⟨b1, hb1⟩
      split
      · rename_i hbe
        obtain ⟨hlt2, hk2⟩ := hb1.mp hbe
        have hqe : q.«end».val < toks.val.length := by rw [← hs1]; exact hlt2
        have hke := kindAt_of_at toks s1 q.«end».val .TstringEnd hs1 hlt2 hk2
        have hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n tstringAlt)
            (.ok (.seq [.tok pos.val, .list acc', .tok q.«end».val]) (q.«end».val + 1)) := by
          refine lift_tok_ev st _ _ _ _ _ _ hk' ?_
          refine starR_ok st src toks _ _ _ _ _ acc' (by simpa using c10) ?_
          exact eventually_const (fun n => by
            rw [sq_end_tok st src toks .TstringEnd n _ _ hke]
            simp)
        refine WP.spec_mono (tstring_tail_spec h32 st toks src seeds hr pos f s1 q acc' g1 hpl hqe
          (by have := c2; rw [hi1] at this; scalar_tac) (by simpa [hs1] using hk2) hmeans hev c4 c5) ?_
        rintro ⟨r', s'⟩ h
        exact AltPost.lift g2 h
      · rename_i hbe
        have hke := kindAt_of_not_at toks s1 q.«end».val .TstringEnd hs1 (fun h => hbe (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        refine ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
        refine lift_tok_ev st _ _ _ _ _ _ hk' ?_
        refine starR_ok st src toks _ _ _ _ _ acc' (by simpa using c10) ?_
        exact eventually_const (fun n => by
          rw [sq_end_tok_no st src toks .TstringEnd n _ _ hke])
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .TstringStart ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      show SQ st (specSrc src) (specToks toks) n _ [] pos.val = some .fail
      rw [SQ_tok]
      simp [hk'])⟩

theorem tstring_raw_step (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hP : RuleSpec st toks src .tstring_middle string.parse_tstring_middle x) :
    RawSpec st toks src .tstring string.tstring_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [tstring_raw_eq]
  refine raw_of_alt st toks src seeds .tstring _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (tstring_alt h32 st toks src seeds pos x _ (by scalar_tac) hfit he hr hP))
  rw [chain_run st _ _ .tstring pos.val [] tstringAlt (tstring_not_leftRec st) (tstring_body st) n]
  rfl

theorem parse_tstring_step (h32 : U32.max < Usize.max) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .tstring_middle string.parse_tstring_middle c) :
    RuleSpec st toks src .tstring string.parse_tstring b := by
  rw [parse_tstring_eq]
  exact memo_rule_step st toks src .Tstring string.tstring_raw tstring_dispatch_eq b
    (fun c hc => tstring_raw_step h32 st toks src hr c (hP c hc))

end seedbed_python.parser
