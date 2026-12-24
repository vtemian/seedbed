import Spec.TypeScript.Lexical.Run
import Spec.TypeScript.Lexical.StringLiteral

namespace Spec.TypeScript

def beforeQuote (quote : StringQuote) (b : Nat) (_ : Source) : Bool := b != quote.byte

def jsxAttributeBody (src : Source) (pos start : Nat) (quote : StringQuote) :
    Except Diagnostic (Option Span) :=
  let close := runEnd (beforeQuote quote) src start
  match readByte src close with
  | none => .error ⟨.unterminatedString, close⟩
  | some last => .ok (some ⟨pos, last.next⟩)

def jsxAttributeString (src : Source) (pos : Nat) : Except Diagnostic (Option Span) :=
  match stringStart src pos with
  | none => .ok none
  | some (quote, start) => jsxAttributeBody src pos start quote

private theorem splitQuote (quote : StringQuote) (bs : Source) (pos : Nat) :
    ∃ body tail : Source, bs = body ++ tail ∧ quote.byte ∉ body ∧
      runAux (beforeQuote quote) pos bs = pos + body.length ∧
      (tail = [] ∨ ∃ rest, tail = quote.byte :: rest) := by
  induction bs generalizing pos with
  | nil => exact ⟨[], [], rfl, by simp, rfl, .inl rfl⟩
  | cons b bs ih =>
    by_cases h : b = quote.byte
    · subst b
      exact ⟨[], _, rfl, by simp, by simp [runAux, beforeQuote], .inr ⟨bs, rfl⟩⟩
    obtain ⟨body, tail, he, hn, hr, ht⟩ := ih (pos + 1)
    refine ⟨b :: body, tail, by simp [he], by simp [Ne.symm h, hn], ?_, ht⟩
    simpa [runAux, beforeQuote, h, Nat.add_assoc, Nat.add_comm 1] using hr

variable {src : Source} {pos : Nat} {s : Span} {d : Diagnostic}

theorem jsxAttributeString_none :
    jsxAttributeString src pos = .ok none ↔ src[pos]? ≠ some 39 ∧ src[pos]? ≠ some 34 := by
  rw [← stringStart_none]
  unfold jsxAttributeString jsxAttributeBody
  grind

theorem jsxAttributeString_some :
    jsxAttributeString src pos = .ok (some s) ↔
      ∃ q start last, stringStart src pos = some (q, start) ∧
        readByte src (runEnd (beforeQuote q) src start) = some last ∧ s = ⟨pos, last.next⟩ := by
  unfold jsxAttributeString jsxAttributeBody
  split
  · simp_all
  · dsimp only
    split <;> simp_all <;> grind

theorem jsxAttributeString_valid (h : jsxAttributeString src pos = .ok (some s)) :
    s.start = pos ∧ pos + 2 ≤ s.stop ∧ s.stop ≤ src.length := by
  obtain ⟨q, start, last, hs, hl, rfl⟩ := jsxAttributeString_some.mp h
  obtain ⟨hw, hh⟩ := matchBytes_bounds (stringStart_some.mp hs)
  have he : start = pos + 1 := hw
  have hb := (runEnd_bounds (keep := beforeQuote q) (hh (by simp))).1
  obtain ⟨hp, ht⟩ := readByte_progress hl
  exact ⟨rfl, by dsimp only; grind, ht⟩

private theorem attributeSplit (src : Source) (start : Nat) (q : StringQuote) :
    let close := runEnd (beforeQuote q) src start
    ∃ body : Source, src.drop start = body ++ src.drop close ∧ q.byte ∉ body ∧
      (src.drop close = [] ∨ ∃ rest, src.drop close = q.byte :: rest) := by
  obtain ⟨body, tail, he, hn, hr, ht⟩ := splitQuote q (src.drop start) start
  have hd : src.drop (runEnd (beforeQuote q) src start) = tail := by
    rw [runEnd, hr, ← List.drop_drop, he, List.drop_left]
  exact ⟨body, hd.symm ▸ he, hn, hd.symm ▸ ht⟩

theorem jsxAttributeString_bytes (h : jsxAttributeString src pos = .ok (some s)) :
    ∃ q : StringQuote, ∃ body : Source, q.byte ∉ body ∧
      s.bytes src = q.byte :: (body ++ [q.byte]) := by
  have hv := (jsxAttributeString_valid h).2.1
  obtain ⟨q, start, last, hs, hl, rfl⟩ := jsxAttributeString_some.mp h
  obtain ⟨first, hf, he⟩ := Option.bind_eq_some_iff.mp (stringStart_some.mp hs)
  split at he
  next hq =>
    simp only [matchBytes, Option.some.injEq] at he
    obtain ⟨body, hb, hn, ht⟩ := attributeSplit src start q
    have hc := byte_suffix hl
    have eq : last.value = q.byte := by rw [hc] at ht; grind
    have hsuf : src.drop pos = q.byte :: (body ++ [q.byte]) ++ src.drop last.next := by
      rw [byte_suffix hf, he, hq, hb, hc, eq]
      simp
    refine ⟨q, body, hn, ?_⟩
    apply List.append_cancel_right (bs := src.drop last.next)
    rw [← hsuf, Span.bytes]
    dsimp only
    have hd : (src.drop pos).drop (last.next - pos) = src.drop last.next := by
      rw [List.drop_drop, Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ 2) hv)]
    rw [← hd, List.take_append_drop]
  · contradiction

theorem jsxAttributeString_error : jsxAttributeString src pos = .error d ↔
    d = ⟨.unterminatedString, src.length⟩ ∧
      ∃ q start, stringStart src pos = some (q, start) ∧ q.byte ∉ src.drop start := by
  constructor
  · intro h
    unfold jsxAttributeString jsxAttributeBody at h
    split at h
    · contradiction
    next q start hs =>
      dsimp only at h
      split at h
      next he =>
        cases h
        have hb := (matchBytes_bounds (stringStart_some.mp hs)).2 (by simp)
        have hh := (runEnd_bounds (keep := beforeQuote q) hb).2
        have hl : src.length ≤ runEnd (beforeQuote q) src start := by simpa [readByte] using he
        obtain ⟨body, ht, hn, _⟩ := attributeSplit src start q
        simp only [List.drop_eq_nil_of_le hl, List.append_nil] at ht
        exact ⟨by rw [Nat.le_antisymm hh hl], q, start, hs, ht.symm ▸ hn⟩
      · contradiction
  · rintro ⟨rfl, q, start, hs, hn⟩
    obtain ⟨body, ht, _, he⟩ := attributeSplit src start q
    have hb := (matchBytes_bounds (stringStart_some.mp hs)).2 (by simp)
    have hh := (runEnd_bounds (keep := beforeQuote q) hb).2
    rcases he with he | ⟨rest, he⟩
    · have eq := Nat.le_antisymm hh (List.drop_eq_nil_iff.mp he)
      simp [jsxAttributeString, hs, jsxAttributeBody, eq, readByte]
    · simp [ht, he] at hn

private def probe (s : String) (pos : Nat := 0) := jsxAttributeString (Lexical.utf8_text s) pos

example : probe "''" = .ok (some ⟨0, 2⟩) := by cbv
example : probe "x=\"a\\\"b\"" 2 = .ok (some ⟨2, 6⟩) := by cbv
example : probe "'🍐\r\n&amp;'" = .ok (some ⟨0, 13⟩) := by cbv
example : probe "\"\\u{41}\\8\"" = .ok (some ⟨0, 10⟩) := by cbv
example : probe " 'x'" = .ok none := by cbv
example : probe "{x}" = .ok none := by cbv
example : probe "'🍐\n" = .error ⟨.unterminatedString, 6⟩ := by cbv
example : jsxAttributeString [34, 0, 39, 34] 0 = .ok (some ⟨0, 4⟩) := by cbv

end Spec.TypeScript
