import Spec.CSS.Quoted
import Spec.CSS.Spelling
import Spec.CSS.Url

namespace Spec.CSS

def urlSpaces (src : Source) (p last : Nat) : Nat × Nat :=
  match runPoint src p .spaces with
  | none => (last, p)
  | some s =>
    if _h : p < s.next ∧ s.next ≤ src.length then urlSpaces src s.next p else (last, p)
termination_by src.length - p
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le _h.1 _h.2) _h.1

def urlForm (src : Source) (start p : Nat) : Token :=
  let (last, q) := urlSpaces src p p
  if isQuote (peek src q).value then ⟨.function, start, last⟩
  else
    let (kind, stop) := unquotedUrl src q
    ⟨kind, start, stop⟩

def identLike (src : Source) (p : Nat) : Option Token :=
  if startsIdentifier src p then
    let q := runEnd src p .name
    let s := peek src q
    if s.value = 40 then
      if nameMatches src p q [117, 114, 108] then some (urlForm src p s.next)
      else some ⟨.function, p, s.next⟩
    else some ⟨.ident, p, q⟩
  else none

example : identLike [45, 50] 0 = none := by decide
example : identLike [45, 45, 58] 0 = some ⟨.ident, 0, 2⟩ := by decide +kernel
example : identLike [102, 40] 0 = some ⟨.function, 0, 2⟩ := by decide +kernel
example : identLike [85, 92, 55, 50, 32, 108, 40, 41] 0 = some ⟨.url, 0, 8⟩ := by decide +kernel
example : identLike [117, 114, 108, 40, 32, 13, 10, 34] 0 = some ⟨.function, 0, 5⟩ := by decide +kernel
example : identLike [117, 114, 108, 40, 97, 32, 98] 0 = some ⟨.badUrl, 0, 7⟩ := by decide +kernel

end Spec.CSS
