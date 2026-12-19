import NativeLines

open Aeneas Aeneas.Std Result seedbed_python seedbed_python.lexer
open NativeAscii NativeLines Proofs.Lexical.Lines Spec.Lexical Proofs.Lexical.Re Proofs.Lexical.Strings

namespace NativeBlanks

def widthHere (s : List Nat) (i : Nat) : Nat := width (readByte s i) (readByte s (i + 1))

theorem newlineWidth (s : List Nat) (i : Nat) :
    widthHere s i = (newline.longest (s.drop i)).getD 0 := by
  rw [newline_at]
  unfold widthHere width readByte
  generalize s.getD i 0 = a
  generalize s.getD (i + 1) 0 = b
  by_cases ha : a = 13 <;> by_cases hb : b = 10 <;> by_cases hc : a = 10 <;> simp_all

def joined (s : List Nat) (i : Nat) : Except LexError Nat :=
  let w := widthHere s (i + 1)
  let stop := i + 1 + w
  cond (Nat.ble 1 w && Nat.ble (stop+1) s.length) (.ok stop) (.error (.UnexpectedByte i))

theorem joined_eq (s : List Nat) (i : Nat) (h : readByte s i = 92) :
    joined s i = line_joining s i := by
  unfold joined line_joining
  rw [joining_at _ _ h, newlineWidth, newline_at]
  split_ifs
  all_goals
    simp [joined_at_end_of_input, Nat.add_assoc]
  all_goals
    split_ifs <;> simp_all [Nat.succ_le_iff]
    scalar_tac

def skipped (s : List Nat) (i : Nat) : Except LexError Nat :=
  cond (Nat.beq (readByte s i) 92) (joined s i) (.ok (i+1))

def walk (s : List Nat) (f i : Nat) := between_tokens s f i

def onward (s : List Nat) (f : Nat) (x : Except LexError Nat) : Except LexError Nat :=
  x.bind (walk s f)

theorem walkZero (s : List Nat) (i : Nat) : walk s 0 i = .ok i := rfl

theorem walkStep (s : List Nat) (f i : Nat) :
    walk s (f+1) i = cond (blank (readByte s i)) (walk s f (i+1))
      (cond (Nat.beq (readByte s i) 92) (onward s f (joined s i)) (.ok i)) := by
  unfold onward walk
  rcases Nat.lt_or_ge i s.length with g | g
  · rw [between_step s f i g, whitespace_eq, is_backslash]
    by_cases h : s.getD i 0 = 92
    · rw [joined_eq _ _ h]
      unfold blank readByte
      rw [h]
      rfl
    · have h' : (s.getD i 0 == 92) = false := beq_eq_false_iff_ne.mpr h
      have h'' : Nat.beq (readByte s i) 92 = false := h'
      rw [h', h'']
      change (if blank (readByte s i) then _ else _) = _
      cases blank (readByte s i) <;> rfl
  · rw [between_past _ _ _ g, readByte, getD_past _ _ g]
    rfl

def readsJoined (source : Slice U8) (pos : Usize) (v : Except LexError Nat) : Prop :=
  cursor.continuation_end source pos ⦃ r => specEnd r = v ⦄

theorem joinedAt (source : Slice U8) (pos : Usize) (v : Except LexError Nat)
    (room : Nat.ble (pos.val+1) (sourceBytes source).length = true)
    (same : v = joined (sourceBytes source) pos.val) : readsJoined source pos v := by
  have hp : pos.val < source.length := by simpa [sourceBytes, specSrc_length] using room
  unfold readsJoined cursor.continuation_end
  step as ⟨i, hi⟩
  step with line_end_width_eq as ⟨w, hw⟩
  have hi' : i.val = pos.val+1 := by scalar_tac
  rw [← newlineWidth, hi'] at hw
  have hroom := newline_room (parser.specSrc source) i.val (by rw [specSrc_length]; scalar_tac)
  rw [← newlineWidth, hi', ← hw, specSrc_length] at hroom
  step as ⟨e, he⟩
  have he' : e.val = pos.val+1+w.val := by scalar_tac
  rw [same]
  unfold joined sourceBytes
  dsimp only
  simp only [← hw, ← he', specSrc_length]
  split
  next hz =>
    simp [hz, specEnd, specErr]
  next hz =>
    have hpos : 1 ≤ w.val := by scalar_tac
    split
    next ge =>
      have hn : ¬ (e.val+1 ≤ source.length) := by scalar_tac
      simp [specEnd, specErr, hpos, hn]
    next lt =>
      have hy : e.val+1 ≤ source.length := by scalar_tac
      simp [specEnd, hpos, hy]

def readsSkip (source : Slice U8) (pos : Usize) (v : Except LexError Nat) : Prop :=
  cursor.skip_blank source pos ⦃ r => specEnd r = v ⦄

theorem skipAt (source : Slice U8) (pos : Usize) (v : Except LexError Nat)
    (room : Nat.ble (pos.val+1) (sourceBytes source).length = true)
    (same : v = skipped (sourceBytes source) pos.val) : readsSkip source pos v := by
  have hp : pos.val < source.length := by simpa [sourceBytes, specSrc_length] using room
  apply WP.spec_mono (skip_blank_eq source pos hp)
  intro r hr
  rw [hr, same]
  unfold skipped sourceBytes
  split
  next h =>
    rw [joined_eq _ _ h, readByte, h]
    rfl
  next h =>
    have hn : Nat.beq (readByte (parser.specSrc source) pos.val) 92 = false :=
      show ((parser.specSrc source).getD pos.val 0 == 92) = false from beq_eq_false_iff_ne.mpr h
    rw [hn]
    rfl

def readsBlanks (source : Slice U8) (pos : Usize) (v : Except LexError Nat) : Prop :=
  cursor.scan_blanks source pos ⦃ r => specEnd r = v ⦄

theorem blanksAt (source : Slice U8) (pos : Usize) (v : Except LexError Nat)
    (same : v = walk (sourceBytes source) (sourceBytes source).length pos.val) :
    readsBlanks source pos v := by
  subst v
  exact scan_blanks_eq source pos

end NativeBlanks
