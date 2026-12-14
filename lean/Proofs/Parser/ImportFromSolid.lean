import Proofs.Parser.ImportFromBase
import Proofs.Parser.ImportTargets
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem import_from_as_names_solid_body (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize)
    (hfit : SeedsFit .import_from_as_name seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .import_from_as_name import.parse_import_from_as_name y)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    import_from_as_namesBody src s pos y ⦃ r _ => SolidEndL toks r ⦄ := by
  unfold import_from_as_namesBody
  step with hS seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      simp only [SolidEndL]
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      simp only [SolidEndL]
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with gather_step st toks src seeds hr .CommaImportFromAsName (tokThen .Comma import.parse_import_from_as_name)
        .Comma .import_from_as_name y (y.val / 2) first.«end»
        (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator])
        (fun e he' => tok_then_alt st toks src seeds .Comma .import_from_as_name import.parse_import_from_as_name e y
          (y.val / 2)
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he (Nat.le_refl _)
          (SeedsFit.later hfit (by scalar_tac)) hS) s1 first (.val (.node av)) items0 hq0i (Nat.le_refl _)
        g32 g4 g1 (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          simp only [SolidEndL]
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        exact c3

def FromNamesSolid (toks : alloc.vec.Vec token.Token) (src : Slice U8) (st : Spec.Stubs) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .import_from_as_names seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    import.parse_import_from_as_names src s pos b ⦃ r _ => SolidEndL toks r ⦄

theorem import_from_as_names_solid_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .import_from_as_name import.parse_import_from_as_name c) :
    FromNamesSolid toks src st b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [parse_import_from_as_names_eq]
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescendL_zero import_from_as_namesBody src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    exact trivial
  · refine viaDescendL_pos import_from_as_namesBody src s pos b (by scalar_tac) (fun y hy => ?_)
    exact import_from_as_names_solid_body st toks src seeds hr pos y (SeedsFit.lower hfit (by decide)) he hp
      (hS y hy) s hg hml hm hms


theorem orElseV_solid (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f0 fr : ListFn) (F0 : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop)
    (h0 : AltSpecV st toks src seeds pos f0 x F0 f Q) (s : Parser) (hg : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hs0 : f0 src s pos x ⦃ r _ => SolidEndL toks r ⦄)
    (hsr : ∀ s1, Good toks s1 → s1.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → fr src s1 pos x ⦃ r _ => SolidEndL toks r ⦄) :
    orElseV f0 fr src s pos x ⦃ r _ => SolidEndL toks r ⦄ := by
  unfold orElseV
  step with WP.spec_and (h0 s hg hml hm hms) hs0 as ⟨r1, s1, h1, hsol⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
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
      simp only [SolidEndL]
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | some hit =>
      simp only [WP.spec_ok]
      exact hsol
    | none =>
      simp only []
      exact hsr s1 a1 (by rw [a2.1]; exact hml) a5.1 a5.2

theorem targets_plain_solid (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (hfit : SeedsFit .import_from_targets seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hD : FromNamesSolid toks src st x) (s : Parser) (hg : Good toks s)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    targetsPlainFn src s pos x ⦃ r _ => SolidEndL toks r ⦄ := by
  unfold targetsPlainFn import.targets_plain
  step with hD seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, hsol⟩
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
      simp only [SolidEndL]
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
    | some hit =>
      simp only []
      step with at_kind_spec s1 hit.«end» .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      · step*
        subst_vars
        simp only [SolidEndL]
      · simp only [WP.spec_ok]
        exact hsol


theorem targets_paren_solid (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (hfit : SeedsFit .import_from_targets seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hL : ListSpec st toks src .import_from_as_names import.parse_import_from_as_names x)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    targetsParenFn src s pos x ⦃ r _ => SolidEndL toks r ⦄ := by
  have ht := hg.1
  unfold targetsParenFn import.targets_parenthesised
  step with at_kind_spec s pos .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    step with hL seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        simp only [SolidEndL]
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        subst_vars
        simp only [SolidEndL]
      | some names =>
        simp only []
        step with optional_exact s1 names.«end» .Comma
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨after, hopt⟩
        step with at_kind_spec s1 after .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hlt1' : after.val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[after.val]).kind = .Rpar := by
            have := g1.1
            subst this
            exact hk1
          step as ⟨i1, hi1⟩
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (some _)›
          refine ⟨by scalar_tac, by scalar_tac, ?_⟩
          have e : i1.val - 1 = after.val := by scalar_tac
          simp only [e, hkt]
          rfl
        · step*
          subst_vars
          simp only [SolidEndL]
  · step*
    subst_vars
    simp only [SolidEndL]

theorem targets_star_solid (toks : alloc.vec.Vec token.Token) (hr : Room toks) (pos : Usize)
    (s : Parser) (hg : Good toks s) :
    targetsStarFn src s pos x ⦃ r _ => SolidEndL toks r ⦄ := by
  have ht := hg.1
  unfold targetsStarFn import.targets_star
  step with at_kind_spec s pos .Star (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
    step as ⟨i, hi⟩
    step with node_range_exact s pos i hlt hi as ⟨tr, htr⟩
    step with add_node_next toks s (.Alias ⟨tr, none⟩) pos i hg hr hlt hi as ⟨r, s1, f1, f2, f3, f4⟩
    rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hv⟩
    · step as ⟨cf, hcf⟩
      simp only [unbranch] at hcf
      cases cf with
      | Continue v => cases hcf
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [core.result.Result.Err.injEq] at hcf
          subst hcf
          step*
          subst_vars
          simp only [SolidEndL]
    · step as ⟨cf, hcf⟩
      simp only [unbranch] at hcf
      cases cf with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e => cases hcf
      | Continue val =>
        simp only [core.result.Result.Ok.injEq] at hcf
        subst hcf
        step with singleton_seq_content id as ⟨v, hv'⟩
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        refine ⟨by scalar_tac, by scalar_tac, ?_⟩
        have e1 : i.val - 1 = pos.val := by scalar_tac
        have hkt : (toks.val[pos.val]'hlt').kind = .Star := by
          simp only [← ht]; exact hkk
        simp only [e1, hkt]
        rfl
  · step*
    subst_vars
    simp only [SolidEndL]

theorem targets_solid_body (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize)
    (hfit : SeedsFit .import_from_targets seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hL : ListSpec st toks src .import_from_as_names import.parse_import_from_as_names y)
    (hD : FromNamesSolid toks src st y)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    orElseV targetsParenFn (orElseV targetsPlainFn targetsStarFn) src s pos y ⦃ r _ => SolidEndL toks r ⦄ := by
  refine orElseV_solid st toks src seeds pos y _ _ _ (y.val / 2) _
    (targets_paren_alt st toks src seeds pos y _ (Nat.le_refl _) hfit he hp hL) s hg hml hm hms
    (targets_paren_solid st toks src seeds pos y hfit he hp hL s hg hml hm hms) (fun s1 g1 l1 m1 ms1 => ?_)
  refine orElseV_solid st toks src seeds pos y _ _ _ (y.val / 2) _
    (targets_plain_alt st toks src seeds pos y _ (Nat.le_refl _) hfit he hp hL) s1 g1 l1 m1 ms1
    (targets_plain_solid st toks src seeds pos y hfit he hp hD s1 g1 l1 m1 ms1) (fun s2 g2 l2 m2 ms2 => ?_)
  exact targets_star_solid toks hr pos s2 g2

def TargetsSolid (toks : alloc.vec.Vec token.Token) (src : Slice U8) (st : Spec.Stubs) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .import_from_targets seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    import.parse_import_from_targets src s pos b ⦃ r _ => SolidEndL toks r ⦄

theorem targets_solid_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .import_from_as_names import.parse_import_from_as_names c)
    (hD : ∀ c, c.val + 1 = b.val → FromNamesSolid toks src st c) :
    TargetsSolid toks src st b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [parse_import_from_targets_eq]
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescendL_zero _ src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    exact trivial
  · refine viaDescendL_pos _ src s pos b (by scalar_tac) (fun y hy => ?_)
    exact targets_solid_body st toks src seeds hr pos y hfit he hp (hL y hy) (hD y hy) s hg hml hm hms

end seedbed_python.parser
