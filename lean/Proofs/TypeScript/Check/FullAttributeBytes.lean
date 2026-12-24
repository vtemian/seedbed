import Proofs.TypeScript.Check.Spelling
import Spec.TypeScript.Full.CheckAttributes
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.attribute.key

open Spec.TypeScript

def Key.suffix (src : Source) (k : Key) : Source :=
  match k.second with
  | none => []
  | some span => 58 :: (specSpan span).bytes src

def Key.bytes (src : Source) (k : Key) : Source :=
  (specSpan k.first).bytes src ++ k.suffix src

def Token (src : Source) (xs : Source) : Option (U8 × Key) → Prop
  | none => xs = []
  | some (b, k) => xs = b.val :: k.bytes src

private theorem next_segment (src : Source) (k : Key) :
    separator k ⦃ r => Token src (k.suffix src) r ⦄ := by
  obtain ⟨first, tail⟩ := k
  cases tail with
  | none => exact (WP.spec_ok _).mpr rfl
  | some span =>
    rw [separator, WP.spec_ok]
    simp [Token, Key.bytes, Key.suffix]

private theorem finished (src : Source) (k : Key) (past : (specSpan k.first).bytes src = []) :
    separator k ⦃ r => Token src (k.bytes src) r ⦄ := by
  rw [Key.bytes, past, List.nil_append]
  exact next_segment src k

theorem take_spec (src : Slice U8) (k : Key) :
    take src k ⦃ r => Token (specSource src) (k.bytes (specSource src)) r ⦄ := by
  unfold take
  split
  next inside =>
    apply WP.spec_bind (source.read_byte_spec src k.first.start)
    intro got eq
    cases got with
    | none =>
      apply finished
      have past : (specSource src).length ≤ k.first.start.val := by
        by_contra h
        have lt := Nat.lt_of_not_ge h
        simp [readByte, lt] at eq
      simp [specSpan, Span.bytes, List.drop_eq_nil_of_le past]
    | some b =>
      have lt : k.first.start.val < (specSource src).length := by
        by_contra h
        simp [readByte, List.getElem?_eq_none (Nat.le_of_not_gt h)] at eq
      simp [readByte, lt, specByteStep] at eq
      obtain ⟨byte, advance⟩ := eq
      apply (WP.spec_ok _).mpr
      have width : k.first.stop.val - k.first.start.val =
          k.first.stop.val - b.next.val + 1 := by scalar_tac
      simp only [Token, Key.bytes, specSpan, Span.bytes, List.drop_eq_getElem_cons lt,
        width, List.take_succ_cons, List.cons_append, Key.suffix, byte, advance]
  next =>
    apply finished
    simp [specSpan, Span.bytes, show k.first.stop.val - k.first.start.val = 0 by scalar_tac]

private theorem stream_steps (src : Slice U8) (a b : Key) (fuel : Nat)
    (room : (a.bytes (specSource src)).length < fuel) :
    stream_loop src a b ⦃ r => r = (a.bytes (specSource src) == b.bytes (specSource src)) ⦄ := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ room)
  | succ fuel ih =>
    rw [stream_loop]
    apply WP.spec_bind (take_spec src a)
    intro left hl
    apply WP.spec_bind (take_spec src b)
    intro right hr
    rcases left with _ | ⟨u, l⟩ <;> rcases right with _ | ⟨v, r⟩ <;>
      simp only [Token] at hl hr <;> rw [hl, hr]
    · exact (WP.spec_ok _).mpr rfl
    · exact (WP.spec_ok _).mpr rfl
    · exact (WP.spec_ok _).mpr rfl
    · change (if u != v then ok false else stream_loop src l r) ⦃ z => z =
        (u.val :: l.bytes (specSource src) == v.val :: r.bytes (specSource src)) ⦄
      split
      · apply (WP.spec_ok _).mpr
        have ne : u.val ≠ v.val := by scalar_tac
        apply Bool.eq_iff_iff.mpr
        simp [ne]
      · have eq : u.val = v.val := by scalar_tac
        have same : (u.val :: l.bytes (specSource src) == v.val :: r.bytes (specSource src)) =
            (l.bytes (specSource src) == r.bytes (specSource src)) := by
          apply Bool.eq_iff_iff.mpr
          simp [eq]
        rw [same]
        rw [hl, List.length_cons] at room
        exact ih l r (Nat.lt_of_succ_lt_succ room)

theorem stream_spec (src : Slice U8) (a b : Key) :
    stream src a b ⦃ r => r = (a.bytes (specSource src) == b.bytes (specSource src)) ⦄ :=
  stream_steps src a b _ (Nat.lt_succ_self _)

end seedbed_typescript.check.attribute.key
