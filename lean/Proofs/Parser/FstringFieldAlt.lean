import Proofs.Parser.FstringFieldEq
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem optional_exact (s : Parser) (pos : Usize) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) :
    parser.optional s pos k ⦃ q =>
      ((∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k) ∧ q.val = pos.val + 1) ∨
      (¬ (∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k) ∧ q.val = pos.val) ⦄ := by
  unfold parser.optional
  step with at_kind_spec s pos k hk as ⟨b, hb⟩
  split
  · rename_i h
    have := hb.mp h
    step as ⟨q, hq⟩
    exact Or.inl ⟨this, hq⟩
  · rename_i h
    simp only [WP.spec_ok]
    exact Or.inr ⟨fun hh => h (hb.mpr hh), trivial⟩

theorem field_alt (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .fstring_replacement_field seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hA : RuleSpec st toks src .annotated_rhs statement.parse_annotated_rhs x)
    (hC : RuleSpec st toks src .fstring_conversion string.parse_fstring_conversion x)
    (hF : RuleSpec st toks src .fstring_full_format_spec string.parse_fstring_full_format_spec x) :
    AltSpec st toks src seeds pos fieldBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n fieldAlt) f
      (FieldQ st src toks pos) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold fieldBody
  step with at_kind_spec s pos .Lbrace kind_lbrace as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lbrace ht hlt hkk
    have hpl : pos.val < toks.val.length := by rw [← ht]; exact hlt
    step as ⟨i1, hi1⟩
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step with hA seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg (by rw [hi1]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi1] at g6
    have hAA := agree_of_agrees (agrees_fuel_le st _ _ .annotated_rhs _ _ hf _ g6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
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
        cases e <;> exact lift_tok st _ _ _ _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hAA (by simp [resErr]))
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          lift_tok st _ _ _ _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hAA (by simp))⟩
      | some value =>
        simp only []
        obtain ⟨vv, hsa, hmv⟩ := g6
        have hev := ev_run hsa
        obtain ⟨g31, g32, g33⟩ := g3
        rcases value with ⟨vid, vend⟩
        have hvlt : vend.val < toks.val.length := lt_of_solid he g4 g32
        unfold fieldAfterRhs
        dsimp only
        step with at_kind_spec s1 vend .Equal kind_equal as ⟨debug, hdbg⟩
        step with optional_exact s1 vend .Equal kind_equal as ⟨ae, hae⟩
        have hs1 := g1.1
        have hml1 : s1.memo.val.length = toks.val.length := by rw [g2.1]; exact hml
        have hpa : pos.val + 1 ≤ vend.val := by rw [hi1] at g31; exact g31
        by_cases hdebug : debug = true
        · obtain ⟨hlt2, hk2⟩ := hdbg.mp hdebug
          rcases hae with ⟨_, hq⟩ | ⟨hno, _⟩
          swap
          · exact absurd ⟨hlt2, hk2⟩ hno
          have hk2' := kindAt_of_at toks s1 vend.val .Equal hs1 hlt2 hk2
          have hnext2 := next_lt_at he hs1 hlt2 hk2 (by simp)
          step with field_after_eq_spec h32 st toks src seeds hr pos x f hf he hfit hC hF s1 g1 hml1 g5 g7 hpl
            vid vv hmv debug (.opt (some (.tok vend.val))) (by simp [Spec.isSome', hdebug]) ae
            (by scalar_tac) (by rw [hq]; exact hnext2) as ⟨r4, s4, ha⟩
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
          rw [hq] at a6
          exact ⟨a1, g2.trans a2, a3, a4, a5,
            lift_tok st _ _ _ _ _ _ _ hk' (lift_ref st _ _ _ _ _ _ _ _ _ hev
              (lift_opttok_hit st _ _ _ _ _ _ _ hk2' a6))⟩
        · have hdf : debug = false := by simpa using hdebug
          have hno : ¬ ∃ h : vend.val < s1.tokens.val.length, (s1.tokens.val[vend.val]).kind = .Equal :=
            fun h => hdebug (hdbg.mpr h)
          rcases hae with ⟨hyes, _⟩ | ⟨_, hq⟩
          · exact absurd hyes hno
          have hk2' := kindAt_of_not_at toks s1 vend.val .Equal hs1 hno
          step with field_after_eq_spec h32 st toks src seeds hr pos x f hf he hfit hC hF s1 g1 hml1 g5 g7 hpl
            vid vv hmv debug (.opt none) (by simp [Spec.isSome', hdf]) ae
            (by scalar_tac) (by rw [hq]; exact hvlt) as ⟨r4, s4, ha⟩
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
          rw [hq] at a6
          exact ⟨a1, g2.trans a2, a3, a4, a5,
            lift_tok st _ _ _ _ _ _ _ hk' (lift_ref st _ _ _ _ _ _ _ _ _ hev
              (lift_opttok_miss st _ _ _ _ _ _ _ hk2' a6))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lbrace ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      show SQ st (specSrc src) (specToks toks) n _ [] pos.val = some .fail
      rw [SQ_tok]
      simp [hk'])⟩

end seedbed_python.parser
