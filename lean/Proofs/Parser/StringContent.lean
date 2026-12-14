import Proofs.Parser.StringRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem byte_at_spec (source : Slice U8) (i : Usize) (b : U8) (hlt : i.val < source.val.length)
    (hb : source.val[i.val]'hlt = b) : (specSrc source)[i.val]? = some b.val := by
  simp [specSrc, hlt, hb]

theorem u8_bne (a n : U8) (k : Nat) (hk : n.val = k) : (a != n) = true ↔ a.val ≠ k := by
  rw [bne_iff_ne]
  constructor
  · intro h hh
    apply h
    scalar_tac
  · intro h hh
    apply h
    rw [hh]
    exact hk

theorem continuation_width_eq (source : Slice U8) (index e : Usize) (h : index.val < e.val)
    (he : e.val ≤ source.length) :
    string.continuation_width source index e ⦃ r =>
      r.val = Spec.continuationWidth (specSrc source) index.val e.val ⦄ := by
  have hlen := Slice.len_val source
  have hlt : index.val < source.val.length := by scalar_tac
  unfold string.continuation_width
  step as ⟨i, hi⟩
  have hs := byte_at_spec source index i hlt (by simpa using hi.symm)
  split
  · rename_i hne
    have : i.val ≠ 92 := (u8_bne i 92#u8 92 (by simp)).mp hne
    simp [Spec.continuationWidth, hs, this]
  · rename_i heq
    have h92 : i.val = 92 := by
      by_contra hc
      exact heq ((u8_bne i 92#u8 92 (by simp)).mpr hc)
    step as ⟨i1, hi1⟩
    split
    · rename_i hge
      simp [Spec.continuationWidth, hs, h92]
      scalar_tac
    · rename_i hlt1
      have hlt2 : index.val + 1 < source.val.length := by scalar_tac
      step as ⟨next, hnext⟩
      have hs1 := byte_at_spec source i1 next (by scalar_tac) (by simpa using hnext.symm)
      rw [show i1.val = index.val + 1 from hi1] at hs1
      split
      · rename_i h10
        have : next.val = 10 := by scalar_tac
        simp [Spec.continuationWidth, hs, h92, hs1, this]
        scalar_tac
      · rename_i hn10
        split
        · rename_i hn13
          have h1 : next.val ≠ 10 := fun h => hn10 (by scalar_tac)
          have h2 : next.val ≠ 13 := (u8_bne next 13#u8 13 (by simp)).mp hn13
          simp [Spec.continuationWidth, hs, h92, hs1, h1, h2]
        · rename_i hn13
          have h1 : next.val ≠ 10 := fun h => hn10 (by scalar_tac)
          have h2 : next.val = 13 := by
            by_contra hc
            exact hn13 ((u8_bne next 13#u8 13 (by simp)).mpr hc)
          step as ⟨i2, hi2⟩
          split
          · rename_i hlt3
            step as ⟨i3, hi3⟩
            have hs2 := byte_at_spec source i2 i3 (by scalar_tac) (by simpa using hi3.symm)
            rw [show i2.val = index.val + 2 from hi2] at hs2
            split
            · rename_i h3
              have : i3.val = 10 := by scalar_tac
              have hlt4 : index.val + 2 < e.val := by scalar_tac
              simp [Spec.continuationWidth, hs, h92, hs1, h2, hs2, this, hlt4]
              scalar_tac
            · rename_i h3
              have : i3.val ≠ 10 := fun h => h3 (by scalar_tac)
              have hlt4 : index.val + 2 < e.val := by scalar_tac
              simp [Spec.continuationWidth, hs, h92, hs1, h2, hs2, this, hlt4]
              scalar_tac
          · rename_i hlt3
            have hlt4 : ¬ index.val + 2 < e.val := by scalar_tac
            simp [Spec.continuationWidth, hs, h92, hs1, h2, hlt4]
            scalar_tac

theorem text_is_empty_loop_eq (source : Slice U8) (e : Usize) (he : e.val ≤ source.length) :
    ∀ (F : Nat) (index : Usize), e.val - index.val < F →
      string.text_is_empty_loop source e index ⦃ r =>
        r = Spec.textEmptyLoop (specSrc source) e.val F index.val ⦄ := by
  intro F
  induction F with
  | zero => intro index h; scalar_tac
  | succ F ih =>
    intro index h
    unfold string.text_is_empty_loop
    split
    · rename_i hlt
      step with WP.spec_and (continuation_width_eq source index e hlt he)
        (continuation_width_spec source index e hlt he) as ⟨w, hw, hw3, hwe⟩
      split
      · rename_i hw0
        have : Spec.continuationWidth (specSrc source) index.val e.val = 0 := by rw [← hw]; scalar_tac
        have hlt' : index.val < e.val := by scalar_tac
        simp [Spec.textEmptyLoop, hlt', this]
      · rename_i hw0
        have hne : Spec.continuationWidth (specSrc source) index.val e.val ≠ 0 := by rw [← hw]; scalar_tac
        step as ⟨index1, hindex1⟩
        step with ih index1 (by scalar_tac) as ⟨r, hr⟩
        rw [hr]
        simp only [Spec.textEmptyLoop, show index.val < e.val from hlt, ↓reduceIte, hne, hindex1, hw]
    · rename_i hlt
      simp [Spec.textEmptyLoop, show ¬ index.val < e.val by scalar_tac]

theorem text_is_empty_eq (source : Slice U8) (range : text.TextRange) (raw : Bool) :
    string.text_is_empty source range raw ⦃ r =>
      r = Spec.textIsEmpty (specSrc source) (specSpan range) raw ⦄ := by
  have hlen : (specSrc source).length = source.val.length := by simp [specSrc]
  have hl := Slice.len_val source
  unfold string.text_is_empty
  dsimp only
  split
  · rename_i hgt
    have : (specSpan range).stop > (specSrc source).length := by
      simp only [specSpan, hlen]; scalar_tac
    simp [Spec.textIsEmpty, this]
  · rename_i hgt
    have hle : ¬ (specSpan range).stop > (specSrc source).length := by
      simp only [specSpan, hlen]; scalar_tac
    split
    · rename_i hraw
      unfold Spec.textIsEmpty
      simp only [hle, hraw, ↓reduceIte]
      simp [specSpan]
    · rename_i hraw
      step with text_is_empty_loop_eq source range.«end» (by scalar_tac) (range.«end».val + 1) range.start
        (by scalar_tac) as ⟨r, hr⟩
      unfold Spec.textIsEmpty
      simp only [hle, hraw, ↓reduceIte]
      simp [specSpan, hr]

theorem escape_end_other (src : List Nat) (i e : Nat) (raw named : Bool) (b : Nat) (hge : ¬ i + 1 ≥ e)
    (hs : src[i + 1]? = some b) (h123 : b ≠ 123) (h125 : b ≠ 125) (h78 : b ≠ 78) :
    Spec.escapeEnd src i e raw named = (i + 2, named) := by
  simp only [Spec.escapeEnd, hge, hs, ↓reduceIte]
  split <;> simp_all

theorem escape_end_78 (src : List Nat) (i e : Nat) (raw named : Bool) (hge : ¬ i + 1 ≥ e)
    (hs : src[i + 1]? = some 78) :
    Spec.escapeEnd src i e raw named =
      if !raw && i + 2 < e && src[i + 2]? == some 123 then (i + 3, true) else (i + 2, named) := by
  simp only [Spec.escapeEnd, hge, hs, ↓reduceIte]

theorem escape_end_eq (source : Slice U8) (index e : Usize) (raw named : Bool) (h : index.val < e.val)
    (he : e.val ≤ source.length) :
    string.escape_end source index e raw named ⦃ r =>
      r.1.val = (Spec.escapeEnd (specSrc source) index.val e.val raw named).1 ∧
      r.2 = (Spec.escapeEnd (specSrc source) index.val e.val raw named).2 ⦄ := by
  have hlen := Slice.len_val source
  unfold string.escape_end
  step as ⟨next, hnext⟩
  split
  · rename_i hge
    have : index.val + 1 ≥ e.val := by scalar_tac
    simp [Spec.escapeEnd, this]
  · rename_i hlt
    have hlt1 : index.val + 1 < e.val := by scalar_tac
    have hlts : next.val < source.val.length := by scalar_tac
    step as ⟨escaped, hesc⟩
    have hs := byte_at_spec source next escaped hlts (by simpa using hesc.symm)
    rw [show next.val = index.val + 1 from hnext] at hs
    have hge : ¬ index.val + 1 ≥ e.val := by scalar_tac
    split
    · rename_i h123
      have : escaped.val = 123 := by scalar_tac
      simp [Spec.escapeEnd, hge, hs, this]
      scalar_tac
    · rename_i h123
      have n123 : escaped.val ≠ 123 := fun hh => h123 (by scalar_tac)
      split
      · rename_i h125
        have : escaped.val = 125 := by scalar_tac
        simp [Spec.escapeEnd, hge, hs, this]
        scalar_tac
      · rename_i h125
        have n125 : escaped.val ≠ 125 := fun hh => h125 (by scalar_tac)
        split
        · rename_i hraw
          step as ⟨i, hi⟩
          by_cases h78 : escaped.val = 78
          · rw [h78] at hs
            rw [escape_end_78 _ _ _ _ _ hge hs]
            simp [hraw]
            scalar_tac
          · rw [escape_end_other _ _ _ _ _ _ hge hs n123 n125 h78]
            simp
            scalar_tac
        · rename_i hraw
          split
          · rename_i h78
            have h78' : escaped.val = 78 := by scalar_tac
            rw [h78'] at hs
            rw [escape_end_78 _ _ _ _ _ hge hs]
            step as ⟨i, hi⟩
            split
            · rename_i hi_lt
              have hlt2 : index.val + 2 < e.val := by scalar_tac
              have hlts2 : i.val < source.val.length := by scalar_tac
              step as ⟨i1, hi1⟩
              have hs2 := byte_at_spec source i i1 hlts2 (by simpa using hi1.symm)
              rw [show i.val = index.val + 2 from by scalar_tac] at hs2
              split
              · rename_i h123b
                have : i1.val = 123 := by scalar_tac
                step as ⟨i2, hi2⟩
                have hraw' : raw = false := by simpa using hraw
                simp [hraw', hlt2, hs2, this]
                scalar_tac
              · rename_i h123b
                have : i1.val ≠ 123 := fun hh => h123b (by scalar_tac)
                have hraw' : raw = false := by simpa using hraw
                simp [hraw', hlt2, hs2, this]
                scalar_tac
            · rename_i hi_lt
              have hlt2 : ¬ index.val + 2 < e.val := by scalar_tac
              simp [hlt2]
              scalar_tac
          · rename_i h78
            have h78' : escaped.val ≠ 78 := fun hh => h78 (by scalar_tac)
            step as ⟨i, hi⟩
            rw [escape_end_other _ _ _ _ _ _ hge hs n123 n125 h78']
            simp
            scalar_tac

def pairModel (src : List Nat) (e : Nat) (raw : Bool) (i : Nat) (named : Bool) (last : Nat) (byte : Nat) :
    Nat × Bool × Nat :=
  if byte = 125 && named then (i + 1, false, i + 1)
  else if byte = 123 || byte = 125 then
    (if e - i ≥ 2 then i + 2 else e, named, if e - i ≥ 2 then i + 2 else e)
  else if byte = 92 then
    ((Spec.escapeEnd src i e raw named).1, (Spec.escapeEnd src i e raw named).2, last)
  else (i + 1, named, last)

theorem last_pair_loop_succ (src : List Nat) (e : Nat) (raw : Bool) (f i : Nat) (named : Bool) (last byte : Nat)
    (hi : i < e) (hle : e ≤ src.length) (hs : src[i]? = some byte) :
    Spec.lastPairLoop src e raw (f + 1) i named last =
      Spec.lastPairLoop src e raw f (pairModel src e raw i named last byte).1
        (pairModel src e raw i named last byte).2.1 (pairModel src e raw i named last byte).2.2 := by
  simp only [Spec.lastPairLoop, hi, hle, hs, pairModel, decide_true, Bool.and_self, ↓reduceIte]
  split
  · rename_i h
    simp []
  · rename_i h
    split
    · rename_i h2
      simp []
    · rename_i h2
      split
      · rename_i h3
        simp []
      · rename_i h3
        simp []

theorem is_brace_eq (b : U8) :
    string.is_brace b ⦃ r => r = true ↔ (b.val = 123 ∨ b.val = 125) ⦄ := by
  unfold string.is_brace
  split
  · simp; exact Or.inl rfl
  · simp; exact Or.inr rfl
  · rename_i h1 h2
    have e1 : b.val ≠ 123 := fun hh => h1 (show b = 123#u8 by scalar_tac)
    have e2 : b.val ≠ 125 := fun hh => h2 (show b = 125#u8 by scalar_tac)
    simp [e1, e2]

theorem pair_step_eq (source : Slice U8) (e : Usize) (raw : Bool) (scan : string.PairScan) (byte : Nat)
    (hi : scan.index.val < e.val) (he : e.val ≤ source.length)
    (hs : (specSrc source)[scan.index.val]? = some byte) :
    string.pair_step source e raw scan ⦃ r =>
      (r.index.val, r.named, r.last.val) =
        pairModel (specSrc source) e.val raw scan.index.val scan.named scan.last.val byte ⦄ := by
  have hlen := Slice.len_val source
  have hlt : scan.index.val < source.val.length := by scalar_tac
  unfold string.pair_step
  step as ⟨b, hb⟩
  have hbs : b.val = byte := by
    have := byte_at_spec source scan.index b hlt (by simpa using hb.symm)
    rw [hs] at this
    exact (Option.some.inj this).symm
  have hb125 : (b = 125#u8) ↔ byte = 125 := by
    constructor
    · intro h; rw [← hbs, h]; rfl
    · intro h; scalar_tac
  have hc : (if b = 125#u8 then ok scan.named else ok false : Result Bool) =
      ok ((decide (byte = 125)) && scan.named) := by
    by_cases h : byte = 125
    · simp [hb125.mpr h, h]
    · have : ¬ b = 125#u8 := fun hh => h (hb125.mp hh)
      simp [this, h]
  rw [hc]
  simp only [bind_ok]
  by_cases hcn : (decide (byte = 125) && scan.named) = true
  · simp only [hcn, ↓reduceIte]
    step as ⟨i, hi⟩
    simp only [pairModel, hcn]
    simp [hi]
  · simp only [hcn, Bool.false_eq_true, ↓reduceIte]
    step with is_brace_eq b as ⟨isb, hisb⟩
    have hbr' : (byte = 123 || byte = 125) = true ↔ (byte = 123 ∨ byte = 125) := by simp
    by_cases hbr : byte = 123 ∨ byte = 125
    · have hisb' : isb = true := hisb.mpr (by rw [hbs]; exact hbr)
      simp only [hisb', ↓reduceIte]
      step as ⟨d, hd⟩
      split
      · rename_i hd2
        step as ⟨nx, hnx⟩
        simp only [pairModel, hcn, hbr'.mpr hbr, ↓reduceIte]
        have : e.val - scan.index.val ≥ 2 := by scalar_tac
        simp [this, hnx]
      · rename_i hd2
        simp only [pairModel, hcn, hbr'.mpr hbr, ↓reduceIte, WP.spec_ok]
        have : ¬ e.val - scan.index.val ≥ 2 := by scalar_tac
        simp [this]
    · have hisb' : isb = false := by
        by_contra hh
        exact hbr (by rw [← hbs]; exact hisb.mp (by simpa using hh))
      simp only [hisb', Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h92
        have h92' : byte = 92 := by rw [← hbs]; scalar_tac
        step with escape_end_eq source scan.index e raw scan.named hi he as ⟨ee1, ee2, hee1, hee2⟩
        have hnb : ¬ (byte = 123 || byte = 125) = true := fun hh => hbr (hbr'.mp hh)
        simp only [pairModel, h92', ↓reduceIte]
        simp [hee1, hee2]
      · rename_i h92
        have h92' : byte ≠ 92 := fun hh => h92 (by rw [← hbs] at hh; scalar_tac)
        step as ⟨i, hi'⟩
        have hnb : ¬ (byte = 123 || byte = 125) = true := fun hh => hbr (hbr'.mp hh)
        simp only [pairModel, hcn, hnb, h92', ↓reduceIte]
        simp [hi']

theorem last_pair_end_loop_eq (source : Slice U8) (e : Usize) (raw : Bool) :
    ∀ (F : Nat) (scan : string.PairScan), e.val - scan.index.val < F →
      string.last_pair_end_loop source e raw scan ⦃ r =>
        r.val = Spec.lastPairLoop (specSrc source) e.val raw F scan.index.val scan.named scan.last.val ⦄ := by
  intro F
  induction F with
  | zero => intro scan h; scalar_tac
  | succ F ih =>
    intro scan h
    have hlen := Slice.len_val source
    unfold string.last_pair_end_loop
    split
    · rename_i hi
      dsimp only
      split
      · rename_i hle
        have hlt : scan.index.val < source.val.length := by scalar_tac
        have hs : (specSrc source)[scan.index.val]? = some (source.val[scan.index.val]'hlt).val := by
          simp [specSrc, hlt]
        step with WP.spec_and (pair_step_eq source e raw scan _ (by scalar_tac) (by scalar_tac) hs)
          (pair_step_spec source e raw scan (by scalar_tac) (by scalar_tac)) as ⟨scan1, hm, hlt1, hle1⟩
        step with ih scan1 (by scalar_tac) as ⟨r, hr⟩
        rw [hr, last_pair_loop_succ _ _ _ _ _ _ _ _ (by scalar_tac) (by simp [specSrc]; scalar_tac) hs]
        have h1 := congrArg Prod.fst hm
        have h2 := congrArg (fun x => x.2.1) hm
        have h3 := congrArg (fun x => x.2.2) hm
        simp only [] at h1 h2 h3
        rw [h1, h2, h3]
      · rename_i hle
        have : ¬ e.val ≤ (specSrc source).length := by simp [specSrc]; scalar_tac
        simp [Spec.lastPairLoop, this]
    · rename_i hi
      simp [Spec.lastPairLoop, show ¬ scan.index.val < e.val by scalar_tac]

theorem last_pair_end_eq (source : Slice U8) (range : text.TextRange) (raw : Bool) :
    string.last_pair_end source range raw ⦃ r =>
      r.val = Spec.lastPairLoop (specSrc source) range.«end».val raw (range.«end».val + 1)
        range.start.val false range.start.val ⦄ := by
  unfold string.last_pair_end
  exact last_pair_end_loop_eq source range.«end» raw (range.«end».val + 1) ⟨range.start, false, range.start⟩
    (by simp only []; scalar_tac)

theorem trimmed_range_eq (source : Slice U8) (range : text.TextRange) (raw : Bool) :
    string.trimmed_range source range raw ⦃ r =>
      specSpan r = Spec.trimmedRange (specSrc source) (specSpan range) raw ⦄ := by
  unfold string.trimmed_range
  step with last_pair_end_eq source range raw as ⟨last, hlast⟩
  simp only [Spec.trimmedRange, specSpan, ← hlast]
  split
  · rename_i h1
    have h1' : last.val > range.start.val := by scalar_tac
    split
    · rename_i h2
      have h2' : last.val < range.end.val := by scalar_tac
      step with text_is_empty_eq source { range with start := last } raw as ⟨b, hb⟩
      split
      · rename_i hbt
        have hb' : Spec.textIsEmpty (specSrc source) ⟨last.val, range.end.val⟩ raw = true := by
          rw [← hbt]; exact hb.symm
        simp [h1', h2', hb']
      · rename_i hbt
        have hb' : Spec.textIsEmpty (specSrc source) ⟨last.val, range.end.val⟩ raw = false := by
          have : b = false := by simpa using hbt
          rw [← this]; exact hb.symm
        simp [h1', h2', hb']
    · rename_i h2
      have h2' : ¬ last.val < range.end.val := by scalar_tac
      simp [h1', h2']
  · rename_i h1
    have h1' : ¬ last.val > range.start.val := by scalar_tac
    simp [h1']

end seedbed_python.parser
