import NativeUtf8
open Aeneas Aeneas.Std Result seedbed_python seedbed_python.lexer
open NativeAscii NativeUtf8 Proofs.Lexical.Lines Spec.Lexical

namespace NativeText

def spellAll : List Nat → List Nat
  | [] => []
  | c :: cs => glue (spelling c) (spellAll cs)

def areScalars : List Nat → Bool
  | [] => true
  | c :: cs => scalar c && areScalars cs

theorem spellNil : spellAll [] = [] := rfl
theorem spellCons (c : Nat) (cs : List Nat) :
    spellAll (c :: cs) = glue (spelling c) (spellAll cs) := rfl

theorem validNil : areScalars [] = true := rfl
theorem validCons (c : Nat) (cs : List Nat) (hs : scalar c = true)
    (ht : areScalars cs = true) : areScalars (c :: cs) = true := by
  simp only [areScalars, hs, ht, Bool.and_self]

def status (s : List Nat) := lexical_source_character s

theorem skipValid (codes rest : List Nat) (hs : areScalars codes = true)
    (hnz : ∀ j, j < (spellAll codes).length → 0 < (spellAll codes ++ rest).getD j 0) :
    status (spellAll codes ++ rest) = (status rest).map (shiftErr (spellAll codes).length) := by
  induction codes with
  | nil =>
    simp only [spellNil, List.nil_append, List.length_nil]
    cases status rest <;> simp [shiftErr_zero]
  | cons c cs ih =>
    rw [areScalars, Bool.and_eq_true] at hs
    rw [spellCons, glue, spelling_eq, List.length_append, List.append_assoc] at hnz ⊢
    have hc : c ≠ 0 := by
      intro h
      subst c
      have ha : utf8 0 = [0] := by decide
      rw [ha] at hnz
      simpa using hnz 0 (by simp)
    have htail : status (spellAll cs ++ rest) =
        (status rest).map (shiftErr (spellAll cs).length) := by
      apply ih hs.2
      intro j hj
      have hj' := hnz ((utf8 c).length + j) (Nat.add_lt_add_left hj _)
      rwa [← drop_getD, List.drop_left] at hj'
    have hdec : decode (utf8 c ++ (spellAll cs ++ rest)) = some (c, (utf8 c).length) :=
      (decode_eq_some _ _ _).mpr ⟨(scalar_eq c).symm.trans hs.1, ⟨_, rfl⟩, rfl⟩
    unfold status at htail ⊢
    rw [lsc_decode _ _ _ hdec, ite_eq_right hc, List.drop_left, htail, Option.map_map]
    congr 1
    funext x
    exact shiftErr_add _ _ x

def accepted (s : List Nat) (i : Nat) : Prop :=
  status s = (status (tail s i)).map (shiftErr i)

theorem acceptedOf (s codes : List Nat) (i : Nat) (hs : areScalars codes = true)
    (hw : (spellAll codes).length = i) (eq : glue (spellAll codes) (tail s i) = s)
    (hnz : ∀ j, Nat.ble (j+1) i = true → Nat.ble 1 (readByte s j) = true) : accepted s i := by
  have h := skipValid codes (tail s i) hs
  unfold glue at eq
  rw [hw, eq] at h
  exact h fun j hj => Nat.le_of_ble_eq_true (hnz j (Nat.ble_eq.mpr hj))

theorem success (s : List Nat) (good : accepted s s.length) : none = status s := by
  unfold accepted tail status at good
  rw [List.drop_length, lsc_nil] at good
  exact good.symm

theorem unexpected (s : List Nat) (i : Nat) (good : accepted s i)
    (inside : Nat.ble (i+1) s.length = true)
    (bad : ∀ c rest, scalar c = true → tail s i = glue (spelling c) rest → False) :
    some (LexError.UnexpectedByte i) = status s := by
  have hne : tail s i ≠ [] := by
    have hi := Nat.le_of_ble_eq_true inside
    apply List.length_pos_iff.mp
    rw [tail, List.length_drop]
    scalar_tac
  have hnone : decode (tail s i) = none := by
    cases h : decode (tail s i) with
    | none => rfl
    | some p =>
      obtain ⟨c, n⟩ := p
      obtain ⟨hs, ⟨rest, eq⟩, _⟩ := (decode_eq_some _ _ _).mp h
      exact False.elim (bad c rest ((scalar_eq c).trans hs) (by rw [glue, spelling_eq, eq]))
  rw [good, status, lsc_none _ hnone hne]
  rfl

theorem nullError (s : List Nat) (i : Nat) (good : accepted s i)
    (inside : Nat.ble (i+1) s.length = true) (zero : readByte s i = 0) :
    some (LexError.NullByte i) = status s := by
  have hi : i < s.length := Nat.le_of_ble_eq_true inside
  have hx : tail s i = 0 :: tail s (i+1) := by
    rw [tail, tail, List.drop_eq_getElem_cons hi]
    have hzero : s[i] = 0 := by simpa [readByte, List.getD, hi] using zero
    rw [hzero]
  rw [good, hx, status, lsc_decode _ _ _ (decode_ascii _ _ (by decide)), ite_eq_left rfl]
  rfl

def readsText (source : Slice U8) (v : Option LexError) : Prop :=
  encoding.check_text source ⦃ r => specCheck r = v ⦄

theorem textAt (source : Slice U8) (v : Option LexError) (same : v = status (sourceBytes source)) :
    readsText source v := by
  rw [same]
  exact check_text_eq source

end NativeText
