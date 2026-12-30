import Spec.CSS.Token

namespace Spec.CSS

def forbiddenUrl (c : Nat) : Bool :=
  between 1 c 8 || c == 11 || between 14 c 31 || c == 127 ||
  c == 34 || c == 39 || c == 40 || c == 92

def urlItem (src : Source) (s : Scalar) : Bool × Nat :=
  if whitespace s.value then
    let q := runEnd src s.next .spaces
    let c := (peek src q).value
    (c != 0 && c != 41, q)
  else if validEscape src s then (false, (readEscaped src s.next).next)
  else (forbiddenUrl s.value, s.next)

def urlTail (src : Source) (p : Nat) : Bool × Nat :=
  let s := peek src p
  if s.value = 0 then (false, p)
  else if s.value = 41 then (false, s.next)
  else
    let item := urlItem src s
    if _h : p < item.2 ∧ item.2 ≤ src.length then
      let rest := urlTail src item.2
      (item.1 || rest.1, rest.2)
    else (false, p)
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1

def unquotedUrl (src : Source) (p : Nat) : Kind × Nat :=
  let out := urlTail src p
  (if out.1 then .badUrl else .url, out.2)

theorem urlTail_eof {src : Source} {p : Nat} (h : src.length ≤ p) :
    urlTail src p = (false, p) := by
  rw [urlTail, peek_end h]
  rfl

theorem urlTail_close {src : Source} {p : Nat} (h : (peek src p).value = 41) :
    urlTail src p = (false, (peek src p).next) := by
  rw [urlTail]
  simp [h]

example : unquotedUrl [97, 92, 41, 98, 41, 33] 0 = (.url, 5) := by decide +kernel
example : unquotedUrl [97, 13, 10, 41, 33] 0 = (.url, 4) := by decide +kernel
example : unquotedUrl [97, 32, 98, 92, 41, 99, 41, 33] 0 = (.badUrl, 7) := by decide +kernel
example : unquotedUrl [97, 92, 12, 98] 0 = (.badUrl, 4) := by decide +kernel

end Spec.CSS
