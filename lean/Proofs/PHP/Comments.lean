import Proofs.PHP.Boundaries
import Spec.PHP.Full.Comments
open Aeneas Aeneas.Std Result

namespace seedbed_php.comment

open Spec.PHP

private theorem doc_bytes (s : Source) :
    Full.Comment.doc s =
      (byteIs s 0 42 && (byteIs s 1 32 || byteIs s 1 9 || byteIs s 1 10 || byteIs s 1 13)) := by
  match s with
  | [] | [_] => simp [Full.Comment.doc, byteIs, readByte]
  | a :: b :: rest =>
    by_cases h : a = 42
    · subst a
      apply Bool.eq_iff_iff.mpr
      simp [Full.Comment.doc, space, byteIs, readByte]
    · simp [Full.Comment.doc, byteIs, readByte, h]

private theorem read_bytes (s : Source) (pos : Nat) (property : Bool) :
    Full.Comment.read s pos property =
      if byteIs s 0 35 then
        if property || !byteIs s 1 91 then some (Full.Comment.line (s.drop 1) (pos + 1)) else none
      else if byteIs s 0 47 then
        if byteIs s 1 42 then some (Full.Comment.multi (s.drop 2) (pos + 2))
        else if byteIs s 1 47 then some (Full.Comment.line (s.drop 2) (pos + 2)) else none
      else none := by
  cases s with
  | nil => rfl
  | cons a rest =>
    by_cases h : a = 35
    · subst a
      cases rest <;> simp [Full.Comment.read, byteIs, readByte]
    by_cases k : a = 47
    · subst a
      cases rest with
      | nil => rfl
      | cons b tail =>
        by_cases hb : b = 42
        · subst b
          rfl
        by_cases hs : b = 47
        · subst b
          rfl
        simp [Full.Comment.read, byteIs, readByte, hb, hs]
    · simp [Full.Comment.read, byteIs, readByte, h, k]

def specComment (c : Comment) : Full.Comment :=
  ⟨c.stop.val, c.documentation, c.unfinished⟩

@[step]
theorem marker_spec (src : Slice U8) (pos : Usize) (mode : Bool) :
    marker src pos mode ⦃ r => r = Full.Comment.marker mode ((specSource src).drop pos.val) ⦄ := by
  unfold marker
  cases mode <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  all_goals
    repeat' step as ⟨b, hb⟩
    simp [Full.Comment.marker, *]

theorem boundary_loop_spec (src : Slice U8) (pos : Usize) (mode : Bool) :
    boundary_loop src pos mode ⦃ r => r.val = Full.Comment.boundary mode (specSource src) pos.val ⦄ := by
  unfold boundary_loop
  dsimp only
  have len : (specSource src).length = src.length := by simp [specSource]
  split
  · have hp : pos.val < (specSource src).length := by scalar_tac
    step as ⟨hit, h⟩
    rw [Full.Comment.boundary_step mode hp, ← h]
    cases hit
    case true => simp
    simp only [Bool.false_eq_true, ite_false]
    step as ⟨next, hn⟩
    rw [← show next.val = pos.val + 1 by scalar_tac]
    exact boundary_loop_spec src next mode
  · have hp : (specSource src).length ≤ pos.val := by scalar_tac
    simp [Full.Comment.boundary, List.drop_eq_nil_of_le hp, Full.Comment.width]
termination_by (specSource src).length - pos.val
decreasing_by scalar_tac

@[step]
theorem boundary_spec (src : Slice U8) (pos : Usize) (mode : Bool) :
    boundary src pos mode ⦃ r => r.val = Full.Comment.boundary mode (specSource src) pos.val ⦄ :=
  boundary_loop_spec src pos mode

@[step]
theorem block_spec (src : Slice U8) (pos : Usize) :
    block src pos ⦃ r => specComment r = Full.Comment.multi ((specSource src).drop pos.val) pos.val ⦄ := by
  unfold block
  step as ⟨star, hstar⟩
  step as ⟨sp, hsp⟩
  step as ⟨tab, ht⟩
  step as ⟨lf, hl⟩
  step as ⟨cr, hc⟩
  step as ⟨stop, hs⟩
  let s := (specSource src).drop pos.val
  have len : s.length = src.length - pos.val := by simp [s, specSource]
  have hi := (Full.Comment.first true s).1
  change stop.val = pos.val + Full.Comment.width true s at hs
  have doc : Full.Comment.doc s = (star && (sp || tab || lf || cr)) := by
    rw [doc_bytes, hstar, hsp, ht, hl, hc]
  have room := (Full.Comment.multi_bound s pos.val).2
  unfold Full.Comment.multi at room ⊢
  dsimp only at room ⊢
  split
  next eof =>
    have eq : Full.Comment.width true s = s.length := by scalar_tac
    simp [specComment, eof, eq, doc, hs, show (specSource src).drop pos.val = s by rfl]
  next hit =>
    have ne : Full.Comment.width true s ≠ s.length := by scalar_tac
    rw [ite_eq_right ne] at room
    dsimp only at room
    have bound : stop.val + 2 ≤ src.length := by scalar_tac
    step as ⟨last, he⟩
    simp [specComment, hit, ne, doc, he, hs, show (specSource src).drop pos.val = s by rfl]

@[step]
theorem read_comment_spec (src : Slice U8) (pos : Usize) (property : Bool) :
    read_comment src pos property ⦃ r => r.map specComment =
      Full.Comment.read ((specSource src).drop pos.val) pos.val property ⦄ := by
  unfold read_comment
  have len : (specSource src).length = src.length := by simp [specSource]
  rw [read_bytes]
  step as ⟨hash, hh⟩
  rw [← hh]
  cases hash
  case true =>
    have room := byteIs_lt hh.symm
    rw [List.length_drop, len] at room
    have hp : pos.val + 1 ≤ src.length := by scalar_tac
    simp only [ite_true]
    cases property
    case' false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_or]
      step as ⟨bracket, hb⟩
      rw [← hb]
      cases bracket
      case true => simp
    all_goals
      simp only [ite_true, Bool.true_or, Bool.not_false, Bool.false_eq_true, ite_false]
      step as ⟨start, hstart⟩
      step as ⟨stop, hs⟩
      simp [specComment, hs, Full.Comment.line, Full.Comment.boundary, hstart]
  simp only [Bool.false_eq_true, ite_false]
  step as ⟨slash, hslash⟩
  rw [← hslash]
  cases slash
  · simp
  simp only [ite_true]
  step as ⟨star, hstar⟩
  rw [← hstar]
  cases star
  case true =>
    have room := byteIs_lt hstar.symm
    rw [List.length_drop, len] at room
    have hp : pos.val + 2 ≤ src.length := by scalar_tac
    simp only [ite_true]
    step as ⟨start, hstart⟩
    step as ⟨c, hc⟩
    simp [hc, hstart]
  simp only [Bool.false_eq_true, ite_false]
  step as ⟨second, hsecond⟩
  rw [← hsecond]
  cases second
  · simp
  have room := byteIs_lt hsecond.symm
  rw [List.length_drop, len] at room
  have hp : pos.val + 2 ≤ src.length := by scalar_tac
  simp only [ite_true]
  step as ⟨start, hstart⟩
  step as ⟨stop, hs⟩
  simp [specComment, hs, Full.Comment.line, Full.Comment.boundary, hstart]

theorem read_comment_progress (src : Slice U8) (pos : Usize) (property : Bool) :
    read_comment src pos property ⦃ r => ∀ c, r = some c → pos.val < c.stop.val ∧ c.stop.val ≤ src.length ⦄ := by
  apply WP.spec_mono (read_comment_spec src pos property)
  rintro _ h c rfl
  have bounds := Full.Comment.progress (c := specComment c) h.symm
  simp only [specComment, List.length_drop, specSource, List.length_map] at bounds
  scalar_tac

end seedbed_php.comment
