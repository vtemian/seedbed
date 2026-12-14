import Proofs.Parser.ArgGatherAlt
import Proofs.Parser.KvPair2
import Proofs.Parser.KvLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem args_gather_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (pos0 : Usize)
    (he : EndsEof toks) (hfT : SeedsFit .starred_expression seeds pos0.val)
    (hfA : SeedsFit .assignment_expression seeds pos0.val) (hfE : SeedsFit .expression seeds pos0.val)
    (hT : RuleSpec st toks src .starred_expression argument.parse_starred_expression y)
    (hA : RuleSpec st toks src .assignment_expression expression.parse_assignment_expression y)
    (hE : RuleSpec st toks src .expression expression.parse_expression y)
    (s : Parser) (first : Hit tree.NodeId) (t0 : Spec.PTree Spec.Value) (items0 : alloc.vec.Vec tree.NodeId)
    (hi0 : items0.val = [first.value]) (hpe : pos0.val ≤ first.«end».val)
    (hq : first.«end».val ≤ toks.val.length) (hse : SolidEnd toks first.«end».val) (hgd : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    repeat_separated src s y .CommaArgument ⟨items0, first.«end»⟩ ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ GPostA st toks src seeds f first t0 s' r ⦄ := by
  unfold repeat_separated
  refine WP.spec_mono (repeat_loop_stepA st toks src seeds hr .CommaArgument
    (tokThen .Comma argItemFn) y f pos0
    (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator, argument_item_eq])
    (fun e he' => ga_alt st toks src seeds e y f hf he
      (SeedsFit.later hfT (by scalar_tac)) (SeedsFit.later hfA (by scalar_tac))
      (SeedsFit.later hfE (by scalar_tac)) hT hA hE)
    (toks.val.length - first.«end».val + 1)
    s ⟨items0, first.«end»⟩ [t0] (by simp only []; scalar_tac) hpe
    (by unfold SeqOk; simp only [hi0]; exact ⟨hq, by simp⟩) hse hgd hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3⟩
  refine ⟨a1, a2, ?_⟩
  match r, a3 with
  | .Ok q', ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ =>
    simp only [] at c1 c2 c3 c6 c8 c9
    refine ⟨c1, c2, c3, c4, c5, ids, acc', ?_, c9, c7, ?_⟩
    · rw [c6, hi0]; rfl
    · simpa using c8
  | .Err (.InvalidSyntax _), c => exact c
  | .Err (.TooDeep _), c => exact c
  | .Err .TooLarge, c => exact c

theorem gather_then_noneA (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (p q f : Nat) (t : Spec.PTree Spec.Value) (L : List (Spec.PTree Spec.Value))
    (e' : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemA) (.ok t q))
    (h : IterAns (GA st src toks) toks.val.length [t] q (.ok (.list L) e'))
    (hn : SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e' = none) :
    SQ st (specSrc src) (specToks toks) f (.gather (.tok .Comma) elemA :: rest) acc p = none := by
  rw [sq_gatherA]
  cases hr : cx st (specSrc src) (specToks toks) p f elemA with
  | none => rfl
  | some a =>
    have hu := eventually_unique (cx_mono st (specSrc src) (specToks toks) p elemA) hev f hr
    subst hu
    simp only [Option.bind_some, gatherKA]
    cases hi : Spec.iterate (GA st src toks f) (toks.val.length + 1) q [t] with
    | none => rfl
    | some a' =>
      obtain ⟨n₀, hn0⟩ := h
      have hfin : Eventually (fun n => Spec.iterate (GA st src toks n) (toks.val.length + 1) q [t])
          (.ok (.list L) e') :=
        ⟨n₀, fun n hn' => hn0 n (toks.val.length + 1) hn' (Nat.lt_succ_of_le (Nat.sub_le _ _))⟩
      have hmono : Mono (fun n => Spec.iterate (GA st src toks n) (toks.val.length + 1) q [t]) :=
        fun n m h => Spec.iterate_le (fun e => ga_mono st src toks e n m h) _ _ (Nat.le_refl _) q [t]
      have hu2 := eventually_unique hmono hfin f hi
      subst hu2
      simpa only [Option.bind_some, kont] using hn

theorem trailing_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfit : SeedsFit .kwargs seeds pos.val)
    (hK : SpecG st toks src .kwargs argument.parse_kwargs y) :
    AltSpecG st toks src seeds pos argument.trailing_keywords y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt .Comma .kwargs)) f
      (fun nodes t hit => ∃ v, t = .seq [.tok pos.val, .val v] ∧ Hitty.mean hit.value v nodes) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold argument.trailing_keywords
  step with at_kind_spec s pos .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Comma ht hlt hkk
    step as ⟨i1, hi1⟩
    have hi1l : i1.val < toks.val.length := by
      rw [hi1]
      exact next_lt_at he ht hlt hkk (by simp)
    step with hK seeds s i1 he (SeedsFit.later hfit (by rw [hi1]; scalar_tac)) hg hi1l hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt .Comma .kwargs)) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) .kwargs).bind
          (tailRes (fun tr => .seq [.tok pos.val, tr])) :=
      funext (fun n => preAlt_yes st _ _ pos.val n .Comma .kwargs hk')
    have hA := agreeG_tail (k := fun tr => .seq [.tok pos.val, tr])
      (Q' := fun t hit => ∃ v, t = .seq [.tok pos.val, .val v] ∧ Hitty.mean hit.value v (viewOf s1))
      (agreeG_of_agreesG (by rw [hi1] at g6; exact agreesG_fuel_le st _ _ .kwargs _ _ hf _ g6)
        (Q := fun t hit => ∃ v, t = .val v ∧ Hitty.mean hit.value v (viewOf s1)) (fun v _ h => ⟨v, rfl, h⟩))
      (fun (t : Spec.PTree Spec.Value) (hit : Hit ArgsT) (hh : ∃ v, t = .val v ∧ Hitty.mean hit.value v (viewOf s1)) =>
        match hh with | ⟨v, htv, hmv⟩ => ⟨v, by rw [htv], hmv⟩)
    rw [← hF] at hA
    exact ⟨g1, g2, hitOkG_shift g3 (by scalar_tac), g4, IfOk.and g5 g7, hA⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit ArgsT))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt_no st _ _ _ n .Comma
      .kwargs (kindAt_of_not_at toks s pos.val .Comma ht (fun h => hb (hbb.mpr h))))⟩

end seedbed_python.parser
