import Spec.TypeScript.Lexical.LegacyEscape
import Spec.TypeScript.Lexical.Run
import Spec.TypeScript.Token

namespace Spec.TypeScript

def AsciiRange (src : Source) (pos stop : Nat) : Prop :=
  ∀ i b, pos ≤ i → i < stop → src[i]? = some b → b < 128

variable {src : Source} {pos mid stop : Nat}

theorem AsciiRange.refl (src : Source) (pos : Nat) : AsciiRange src pos pos := by
  intro i b hl hh
  exact False.elim (Nat.not_lt_of_ge hl hh)

theorem AsciiRange.trans (h : AsciiRange src pos mid) (h' : AsciiRange src mid stop) :
    AsciiRange src pos stop := by
  intro i b hl hh
  rcases Nat.lt_or_ge i mid with hi | hi
  · exact h i b hl hi
  · exact h' i b hi hh

theorem AsciiRange.bytes (h : AsciiRange src pos stop) {b : Nat}
    (hb : b ∈ (Span.mk pos stop).bytes src) : b < 128 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  simp only [Span.bytes, List.getElem?_take, List.getElem?_drop] at hi
  split at hi
  next hl => exact h _ _ (Nat.le_add_right pos i) (Nat.lt_sub_iff_add_lt'.mp hl) hi
  · contradiction

theorem readByte_ascii {step : ByteStep} (h : readByte src pos = some step)
    (ha : step.value < 128) : AsciiRange src pos step.next := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  intro i c hl hh hc
  have hi : pos = i := Nat.le_antisymm hl (Nat.le_of_lt_succ hh)
  subst i
  exact Option.some.inj (hb.symm.trans hc) ▸ ha

theorem matchBytes_ascii {bs : List Nat} (h : matchBytes src pos bs = some stop)
    (ha : ∀ b ∈ bs, b < 128) : AsciiRange src pos stop := by
  induction bs generalizing pos with
  | nil =>
    cases h
    exact AsciiRange.refl _ _
  | cons b bs ih =>
    rw [matchBytes] at h
    obtain ⟨step, hs, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next he =>
      obtain ⟨hb, ht⟩ := List.forall_mem_cons.mp ha
      exact (readByte_ascii hs (he.symm ▸ hb)).trans (ih h ht)
    · contradiction

theorem hexDigit_ascii {b : Nat} (h : (hexDigit b).isSome = true) : b < 128 := by
  unfold hexDigit at h
  grind

private theorem accepts_ascii {b : Nat} {radix : Radix} (h : radix.accepts b = true) : b < 128 := by
  obtain ⟨d, hd, _⟩ := (Option.any_eq_true _ _).mp h
  exact hexDigit_ascii (Option.isSome_iff_exists.mpr ⟨d, hd⟩)

private theorem octalStep_ascii (src : Source) (pos : Nat) :
    AsciiRange src pos (octalStep src pos) := by
  unfold octalStep
  split
  · exact AsciiRange.refl _ _
  next step hs =>
    split
    next hd => exact readByte_ascii hs (accepts_ascii hd)
    · exact AsciiRange.refl _ _

theorem legacyEscape_ascii {e : LegacyEscape} (h : legacyEscape src pos = some e) :
    AsciiRange src pos e.next := by
  unfold legacyEscape at h
  obtain ⟨start, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨first, hf, h⟩ := Option.bind_eq_some_iff.mp h
  have slash := matchBytes_ascii hs (by decide)
  split at h
  · contradiction
  split at h
  next hd =>
    have ha := (slash.trans (readByte_ascii hf (accepts_ascii hd))).trans (octalStep_ascii _ _)
    dsimp only at h
    split at h
    · cases h; exact ha.trans (octalStep_ascii _ _)
    · cases h; exact ha
  · split at h
    next hd => cases h; exact slash.trans (readByte_ascii hf (accepts_ascii hd))
    · contradiction

end Spec.TypeScript
