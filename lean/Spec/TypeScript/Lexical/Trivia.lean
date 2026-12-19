import Spec.TypeScript.Lexical.Run
import Spec.TypeScript.Token

namespace Spec.TypeScript

def beforeLine (b : Nat) (bs : Source) : Bool :=
  (lineTerminatorSequence (b :: bs) 0).isNone

def beforeClose (b : Nat) (bs : Source) : Bool :=
  (matchBytes (b :: bs) 0 [42, 47]).isNone

def blockComment (src : Source) (pos body : Nat) : Except Diagnostic (Option Trivia) :=
  let first := runEnd (fun b bs => beforeClose b bs && beforeLine b bs) src body
  let close := runEnd beforeClose src first
  match matchBytes src close [42, 47] with
  | none => .error ⟨.unterminatedComment, close⟩
  | some stop => .ok (some ⟨.blockComment (first < close), ⟨pos, stop⟩⟩)

def comment (src : Source) (pos : Nat) : Except Diagnostic (Option Trivia) :=
  match matchBytes src pos [47, 47] with
  | some body => .ok (some ⟨.lineComment, ⟨pos, runEnd beforeLine src body⟩⟩)
  | none =>
    match matchBytes src pos [47, 42] with
    | some body => blockComment src pos body
    | none => .ok none

theorem matchBytes_progress {src : Source} {pos stop : Nat} {bs : List Nat}
    (h : matchBytes src pos bs = some stop) (hne : bs ≠ []) :
    pos < stop ∧ stop ≤ src.length := by
  obtain ⟨hl, hb⟩ := matchBytes_bounds h
  exact ⟨hl.symm ▸ Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hne), hb hne⟩

theorem runEnd_le_length {src : Source} {pos : Nat} {keep : Continue}
    (h : pos < runEnd keep src pos) : runEnd keep src pos ≤ src.length := by
  by_cases hp : pos ≤ src.length
  · exact (runEnd_bounds hp).2
  have he : readByte src pos = none := by simp [readByte, List.getElem?_eq_none (Nat.le_of_not_ge hp)]
  rw [runEnd_eof he] at h
  exact False.elim (Nat.lt_irrefl _ h)

theorem blockComment_progress {src : Source} {pos body : Nat} {t : Trivia}
    (hb : pos < body ∧ body ≤ src.length)
    (h : blockComment src pos body = .ok (some t)) :
    t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold blockComment at h
  dsimp only at h
  split at h
  · cases h
  next stop he =>
    cases h
    obtain ⟨hf, hf'⟩ := runEnd_bounds (keep := fun b bs => beforeClose b bs && beforeLine b bs) hb.2
    have hc := (runEnd_bounds (keep := beforeClose) hf').1
    obtain ⟨hs, hs'⟩ := matchBytes_progress he (by decide)
    exact ⟨rfl, Nat.lt_trans (Nat.lt_of_lt_of_le hb.1 (Nat.le_trans hf hc)) hs, hs'⟩

theorem comment_progress {src : Source} {pos : Nat} {t : Trivia}
    (h : comment src pos = .ok (some t)) :
    t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold comment at h
  split at h
  next body hb =>
    cases h
    obtain ⟨hl, hh⟩ := matchBytes_progress hb (by decide)
    obtain ⟨hr, he⟩ := runEnd_bounds (keep := beforeLine) hh
    exact ⟨rfl, Nat.lt_of_lt_of_le hl hr, he⟩
  next =>
    split at h
    next body hb => exact blockComment_progress (matchBytes_progress hb (by decide)) h
    · cases h

namespace Initial

def space (b : Nat) : Bool := b == 9 || b == 11 || b == 12 || b == 32

def triviaStep (src : Source) (pos : Nat) : Except Diagnostic (Option Trivia) :=
  match lineTerminatorSequence src pos with
  | some stop => .ok (some ⟨.lineTerminator, ⟨pos, stop⟩⟩)
  | none =>
    let stop := runEnd (fun b _ => space b) src pos
    if pos < stop then .ok (some ⟨.space, ⟨pos, stop⟩⟩)
    else comment src pos

theorem triviaStep_progress {src : Source} {pos : Nat} {t : Trivia}
    (h : triviaStep src pos = .ok (some t)) :
    t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold triviaStep at h
  split at h
  next stop hs =>
    cases h
    exact ⟨rfl, lineTerminatorSequence_progress hs⟩
  next =>
    dsimp only at h
    split at h
    next hp =>
      cases h
      exact ⟨rfl, hp, runEnd_le_length hp⟩
    · exact comment_progress h

example : triviaStep [120, 9, 11, 12, 32, 13] 1 =
    .ok (some ⟨.space, ⟨1, 5⟩⟩) := by rfl

example : triviaStep [13, 10, 32] 0 =
    .ok (some ⟨.lineTerminator, ⟨0, 2⟩⟩) := by rfl

example : triviaStep [47, 47, 0, 226, 128, 169] 0 =
    .ok (some ⟨.lineComment, ⟨0, 3⟩⟩) := by rfl

example : triviaStep [47, 42, 42, 47, 10] 0 =
    .ok (some ⟨.blockComment false, ⟨0, 4⟩⟩) := by rfl

example : triviaStep [47, 42, 226, 128, 168, 42, 47, 42, 47] 0 =
    .ok (some ⟨.blockComment true, ⟨0, 7⟩⟩) := by rfl

example : triviaStep [47, 42, 47] 0 = .error ⟨.unterminatedComment, 3⟩ := by rfl
example : triviaStep [47, 120, 47] 0 = .ok none := by rfl
example : triviaStep [] 0 = .ok none := by rfl

end Initial
end Spec.TypeScript
