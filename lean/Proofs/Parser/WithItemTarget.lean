import Proofs.Parser.WithItemSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def TargetQ (te : Spec.PTree Spec.Value) (e : Nat) (s : Parser) :
    Spec.PTree Spec.Value → Hit tree.NodeId → Prop :=
  fun t hit => ∃ tv, t = .seq [te, .tok e, .val (.node tv), .empty] ∧ Means (viewOf s) hit.value tv

abbrev WIPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (f : Nat) (e : Usize) (te : Spec.PTree Spec.Value) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks e s' r ∧
    Solid toks r ∧ (∀ h, r = .Ok (some h) → e.val < h.«end».val) ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val) ∧
    Agree (fun n => SQ st (specSrc src) (specToks toks) n withItemR1 [te] e.val) f
      (TargetQ te e.val s') (viewOf s').Big r

theorem with_item_target_agree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (e : Usize)
    (hfit : SeedsFit .star_target seeds (e.val + 1))
    (hS : RuleSpec st toks src .star_target target.parse_star_target x)
    (te : Spec.PTree Spec.Value) (s : Parser) (hg : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    compound.with_item_target src s e x ⦃ r s' => WIPost st toks src seeds f e te s r s' ⦄ := by
  have ht := hg.1
  unfold compound.with_item_target
  step with at_kind_spec s e .KwAs
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s e.val .KwAs ht hlt hkk
    step as ⟨i, hi⟩
    have hlt2 : i.val < toks.val.length := by rw [hi]; exact next_lt_at he ht hlt hkk (by simp)
    have hfit' : SeedsFit .star_target seeds i.val := by rw [hi]; exact hfit
    step with hS seeds s i he hfit' hg hlt2 hml hm hms as ⟨r1, s1, hh⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hh
    have hAA := agree_of_agrees (agrees_fuel_le st _ _ .star_target _ _ hf _ g6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
    rw [hi] at hAA
    have hF : (fun n => SQ st (specSrc src) (specToks toks) n withItemR1 [te] e.val) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (e.val + 1) .star_target).bind
          (kont st (specSrc src) (specToks toks) n [.ahead withItemC] ([te] ++ [.tok e.val])) := by
      funext n
      simp only [withItemR1, SQ_tok, hk', ↓reduceIte, SQ_ref]
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e' =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        refine ⟨g1, g2, trivial, trivial, by simp [resErr], trivial, ?_⟩
        rw [hF]
        cases e' with
        | InvalidSyntax o => exact eventually_bind hAA (eventually_const (fun _ => rfl))
        | TooDeep o =>
          show ((Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] (e.val + 1) .star_target).bind _) = none
          rw [show Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] (e.val + 1) .star_target = none
            from hAA]
          rfl
        | TooLarge => exact hAA
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        refine ⟨g1, g2, trivial, trivial, by simp, ⟨g5, g7⟩, ?_⟩
        rw [hF]
        exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | some target =>
        simp only []
        obtain ⟨tv, hsa, hmv⟩ := g6
        have hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []
            (e.val + 1) .star_target) (.ok (.val (.node tv)) target.«end».val) := by
          rw [← hi]; exact ev_run hsa
        obtain ⟨g31, g32, g33⟩ := g3
        have hte : e.val < target.«end».val := by scalar_tac
        have yes : (Spec.kindAt (specToks toks) target.«end».val = some .Comma ∨
            Spec.kindAt (specToks toks) target.«end».val = some .Rpar ∨
            Spec.kindAt (specToks toks) target.«end».val = some .Colon) →
            WIPost st toks src seeds f e te s (core.result.Result.Ok (some target)) s1 := by
          intro hc
          refine ⟨g1, g2, ⟨hte.le, g32, g33⟩, g4, fun h hh => ?_, IfOk.and g5 g7, ?_⟩
          · cases hh
            exact hte
          · rw [hF]
            refine ⟨.seq [te, .tok e.val, .val (.node tv), .empty],
              eventually_bind hev (eventually_const (fun n => ?_)), tv, rfl, hmv⟩
            simp only [kont]
            simp only [SQ_ahead_c, hc, ↓reduceIte]
            simp
        have no : ¬ (Spec.kindAt (specToks toks) target.«end».val = some .Comma ∨
            Spec.kindAt (specToks toks) target.«end».val = some .Rpar ∨
            Spec.kindAt (specToks toks) target.«end».val = some .Colon) →
            WIPost st toks src seeds f e te s (core.result.Result.Ok none) s1 := by
          intro hc
          refine ⟨g1, g2, trivial, trivial, by simp, ⟨g5, g7⟩, ?_⟩
          rw [hF]
          exact eventually_bind hev (eventually_const (fun n => by
            simp only [kont]
            simp only [SQ_ahead_c, hc, ↓reduceIte]))
        step with at_kind_spec s1 target.«end» .Comma
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        by_cases c1 : b1 = true
        · have hc := kindAt_of_at toks s1 target.«end».val .Comma g1.1 (hb1.mp c1).1 (hb1.mp c1).2
          simp only [c1, ↓reduceIte]
          step*
        · have hc1 := kindAt_of_not_at toks s1 target.«end».val .Comma g1.1 (fun h => c1 (hb1.mpr h))
          simp only [c1, Bool.false_eq_true, ↓reduceIte]
          step with at_kind_spec s1 target.«end» .Rpar
            (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
          by_cases c2 : b2 = true
          · have hc := kindAt_of_at toks s1 target.«end».val .Rpar g1.1 (hb2.mp c2).1 (hb2.mp c2).2
            simp only [c2, ↓reduceIte]
            step*
          · have hc2 := kindAt_of_not_at toks s1 target.«end».val .Rpar g1.1 (fun h => c2 (hb2.mpr h))
            simp only [c2, Bool.false_eq_true, ↓reduceIte]
            step with at_kind_spec s1 target.«end» .Colon
              (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b3, hb3⟩
            by_cases c3 : b3 = true
            · have hc := kindAt_of_at toks s1 target.«end».val .Colon g1.1 (hb3.mp c3).1 (hb3.mp c3).2
              simp only [c3, ↓reduceIte]
              step*
            · have hc3 := kindAt_of_not_at toks s1 target.«end».val .Colon g1.1 (fun h => c3 (hb3.mpr h))
              simp only [c3, Bool.false_eq_true, ↓reduceIte]
              step*
  · rename_i hb
    have hk' := kindAt_of_not_at toks s e.val .KwAs ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    refine ⟨hg, Grow.refl _, trivial, trivial, by simp, ⟨hm, hms⟩, ?_⟩
    exact eventually_const (fun n => by simp [withItemR1, SQ_tok, hk'])

end seedbed_python.parser
