import Spec.TypeScript.Lexical.Punctuator

namespace Spec.TypeScript

private def ascii (s : String) : Source := s.toList.map Char.toNat

private def residual (s : String) (pos : Nat) (goal : Goal) : Option PunctuatorHit := do
  let src := ascii s
  let (_, next) ← contextualPunctuator src pos goal .ts
  punctuator src next .ts

example : punctuator (ascii "x...") 1 .ts = some (.ellipsis, 4) := by decide +kernel
example : punctuator (ascii "..x") 0 .tsx = some (.dot, 1) := by decide +kernel
example : residual "..x" 0 .normal = some (.dot, 2) := by decide +kernel
example : punctuator (ascii "**=") 0 .ts = some (.powerAssign, 3) := by decide +kernel
example : punctuator (ascii "&&=") 0 .ts = some (.logicalAndAssign, 3) := by decide +kernel
example : punctuator (ascii "||=") 0 .ts = some (.logicalOrAssign, 3) := by decide +kernel
example : punctuator (ascii "x") 1 .ts = none := by decide +kernel
example : optionalChainPunctuator (ascii "x?.") 1 = some 3 := by decide +kernel
example : optionalChainPunctuator (ascii "x?.5") 1 = none := by decide +kernel
example : punctuator (ascii "x?.5") 1 .ts = some (.question, 2) := by decide +kernel
example : divisionPunctuator (ascii "x/=y") 1 = some (.slashAssign, 3) := by decide +kernel
example : divisionPunctuator (ascii "x/y") 1 = some (.slash, 2) := by decide +kernel
example : punctuator (ascii "</a>") 0 .tsx = some (.lessSlash, 2) := by decide +kernel
example : typeOpen (ascii "</a>") 0 .ts = some 1 := by decide +kernel
example : typeOpen (ascii "</a>") 0 .tsx = none := by decide +kernel
example : typeOpen (ascii "</*x*/T>") 0 .tsx = some 1 := by decide +kernel
example : typeOpen (ascii "<//x") 0 .tsx = none := by decide +kernel
example : typeOpen (ascii "f<<T>") 1 .ts = some 2 := by decide +kernel
example : residual "f<<T>" 1 .typeDelimiter = some (.less, 3) := by decide +kernel
example : typeOpen (ascii "<<=") 0 .ts = none := by decide +kernel
example : typeOpen (ascii "<=") 0 .ts = none := by decide +kernel
example : punctuator (ascii "T>>>=") 1 .ts = some (.unsignedRightShiftAssign, 5) := by decide +kernel
example : typeClose (ascii "T>>>=") 1 = some 2 := by decide +kernel
example : residual "T>>>=" 1 .typeDelimiter = some (.rightShiftAssign, 5) := by decide +kernel
example : residual "T>>=" 1 .jsxTag = some (.greaterEqual, 4) := by decide +kernel
example : residual "T>=" 1 .regex = some (.equal, 3) := by decide +kernel
example : typePrefix (ascii ":*=") 1 = some (.star, 2) := by decide +kernel
example : residual ":*=>" 1 .typeDelimiter = some (.arrow, 4) := by decide +kernel
example : typePrefix (ascii "??T") 0 = some (.question, 1) := by decide +kernel
example : residual "???=" 0 .typeDelimiter = some (.nullishAssign, 4) := by decide +kernel
example : typePrefix (ascii "??=") 0 = none := by decide +kernel
example : typePrefix (ascii "**=") 0 = none := by decide +kernel

end Spec.TypeScript
