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

def singleLineComment (src : Source) (pos : Nat) : Option Trivia :=
  match matchBytes src pos [47, 47] with
  | some body => some ⟨.lineComment, ⟨pos, runEnd beforeLine src body⟩⟩
  | none => none

def multiLineComment (src : Source) (pos : Nat) : Except Diagnostic (Option Trivia) :=
  match matchBytes src pos [47, 42] with
  | some body => blockComment src pos body
  | none => .ok none

def comment (src : Source) (pos : Nat) : Except Diagnostic (Option Trivia) :=
  match singleLineComment src pos with
  | some t => .ok (some t)
  | none => multiLineComment src pos

theorem matchBytes_progress {src : Source} {pos stop : Nat} {bs : List Nat}
    (h : matchBytes src pos bs = some stop) (hne : bs ≠ []) :
    pos < stop ∧ stop ≤ src.length := by
  obtain ⟨hl, hb⟩ := matchBytes_bounds h
  exact ⟨hl.symm ▸ Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hne), hb hne⟩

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

theorem singleLineComment_progress {src : Source} {pos : Nat} {t : Trivia}
    (h : singleLineComment src pos = some t) :
    t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold singleLineComment at h
  split at h
  next body hb =>
    cases h
    obtain ⟨hl, hh⟩ := matchBytes_progress hb (by decide)
    obtain ⟨hr, he⟩ := runEnd_bounds (keep := beforeLine) hh
    exact ⟨rfl, Nat.lt_of_lt_of_le hl hr, he⟩
  · cases h

theorem multiLineComment_progress {src : Source} {pos : Nat} {t : Trivia}
    (h : multiLineComment src pos = .ok (some t)) :
    t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold multiLineComment at h
  split at h
  next body hb => exact blockComment_progress (matchBytes_progress hb (by decide)) h
  · cases h

theorem comment_progress {src : Source} {pos : Nat} {t : Trivia}
    (h : comment src pos = .ok (some t)) :
    t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  unfold comment at h
  split at h
  next t' he =>
    cases h
    exact singleLineComment_progress he
  · exact multiLineComment_progress h

end Spec.TypeScript
