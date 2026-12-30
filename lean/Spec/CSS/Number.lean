import Spec.CSS.Run

namespace Spec.CSS

def afterSign (src : Source) (p : Nat) : Nat :=
  let s := peek src p
  if s.value == 43 || s.value == 45 then s.next else p

def withDigits (src : Source) (p q : Nat) : Nat :=
  let stop := runEnd src q .digits
  if q < stop then stop else p

def fractionEnd (src : Source) (p : Nat) : Nat :=
  let s := peek src p
  if s.value = 46 then withDigits src p s.next else p

def exponentEnd (src : Source) (p : Nat) : Nat :=
  let s := peek src p
  if s.value == 69 || s.value == 101 then withDigits src p (afterSign src s.next) else p

def numberEnd (src : Source) (p : Nat) : Option Nat :=
  let start := afterSign src p
  let whole := runEnd src start .digits
  let stop := fractionEnd src whole
  if start < stop then some (exponentEnd src stop) else none

example : numberEnd [45, 46, 53, 101, 43, 50, 112, 120] 0 = some 6 := by decide +kernel
example : numberEnd [49, 46, 50, 69, 45, 51, 37] 0 = some 6 := by decide +kernel
example : numberEnd [46, 49, 46, 50] 0 = some 2 := by decide +kernel
example : numberEnd [53, 46] 0 = some 1 := by decide +kernel
example : numberEnd [49, 101, 43] 0 = some 1 := by decide +kernel
example : numberEnd [43, 46] 0 = none := by decide +kernel
example : numberEnd [45, 101, 49] 0 = none := by decide +kernel

end Spec.CSS
