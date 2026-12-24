import Spec.TypeScript.Lexical.LiteralProjection

namespace Spec.TypeScript.Full.NumberKey

private def decimalText (n : Nat) : List Nat :=
  (toString n).toList.map Char.toNat

private def nearest (a b : Nat) : Nat :=
  let q := a / b
  let twice := a % b * 2
  if twice > b || (twice == b && q % 2 == 1) then q + 1 else q

private def denominator : Nat := 2 ^ 1074

private def roundedUnits (num den : Nat) : Nat :=
  let scaled := num * denominator
  let step := 2 ^ ((scaled / den).log2 - 52)
  nearest scaled (den * step) * step

private def ratio (scale : Int) : Nat × Nat :=
  (10 ^ scale.toNat, 10 ^ (-scale).toNat)

private def candidate (units : Nat) (scale : Int) : Option Nat := do
  let (num, den) := ratio scale
  let top := units * den
  let bottom := denominator * num
  let best := nearest top bottom
  if roundedUnits (best * num) den == units then return best
  let other := if best * bottom > top then best - 1 else best + 1
  guard (roundedUnits (other * num) den == units)
  return other

private def shortest (units : Nat) : Nat → Int → Nat × Int
  | 0, scale =>
    let (num, den) := ratio scale
    (nearest (units * den) (denominator * num), scale)
  | fuel + 1, scale =>
    match candidate units scale with
    | some rounded => (rounded, scale)
    | none => shortest units fuel (scale - 1)

private def render (value : Nat) (scale : Int) : List Nat :=
  let raw := decimalText value
  let point := scale + raw.length
  let digits := (raw.reverse.dropWhile (· == 48)).reverse
  if 0 < point && point ≤ 21 then
    let n := point.toNat
    if n < digits.length then digits.take n ++ [46] ++ digits.drop n
    else digits ++ List.replicate (n - digits.length) 48
  else if -6 < point && point ≤ 0 then
    [48, 46] ++ List.replicate (-point).toNat 48 ++ digits
  else
    let mantissa := if digits.length ≤ 1 then digits else digits.take 1 ++ [46] ++ digits.drop 1
    let exponent := point - 1
    mantissa ++ [101, if exponent < 0 then 45 else 43] ++ decimalText exponent.natAbs

private def decimalKey (num den : Nat) : List Nat :=
  let units := roundedUnits num den
  if units == 0 then [48]
  else if units ≥ 2 ^ 2098 then [73, 110, 102, 105, 110, 105, 116, 121]
  else
    let guess := Int.ofNat (decimalText units).length - Int.ofNat (decimalText denominator).length
    let (a, b) := ratio guess
    let exponent := if units * b < denominator * a then guess - 1 else guess
    let (value, scale) := shortest units 16 exponent
    render value scale

private def readDigits (base cap : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun n d => min cap (n * base + (hexDigit d).getD 0)) 0

private def signedExponent (bound : Nat) : List Nat → Int
  | 45 :: rest => -(Int.ofNat (readDigits 10 bound rest))
  | 43 :: rest => Int.ofNat (readDigits 10 bound rest)
  | rest => Int.ofNat (readDigits 10 bound rest)

private def decimal (raw : List Nat) : List Nat :=
  let (body, exp) := raw.span (fun b => b != 69 && b != 101)
  let (whole, fraction) := body.span (· != 46)
  let digits := (whole ++ fraction.drop 1).dropWhile (· == 48)
  let power := signedExponent (raw.length + 400) (exp.drop 1) - Int.ofNat (fraction.length - 1)
  let position := power + Int.ofNat digits.length
  if digits.isEmpty || position < -323 then [48]
  else if position > 309 then [73, 110, 102, 105, 110, 105, 116, 121]
  else
    let (front, tail) := digits.splitAt 1100
    let significant := if tail.any (· != 48) then front ++ [49] else front
    let (a, b) := ratio (position - Int.ofNat significant.length)
    decimalKey (readDigits 10 (10 ^ 1101) significant * a) b

def read (src : Source) (span : Span) : Option (List Nat) :=
  (replayNumber src span).map fun info =>
    let raw := (span.bytes src).filter (· != 95)
    if info.radix == .decimal then decimal raw
    else decimalKey (readDigits info.radix.base (2 ^ 1024) (raw.drop 2)) 1

theorem read_lexical {src : Source} {span : Span} :
    (read src span).isSome = (replayNumber src span).isSome := by
  unfold read
  cases replayNumber src span <;> rfl

example : nearest 5 2 = 2 ∧ nearest 7 2 = 4 := by decide
example : read [48, 120, 70] ⟨0, 3⟩ = some [49, 53] := by decide +kernel
example : read [49, 46, 48] ⟨0, 3⟩ = some [49] := by decide +kernel

end Spec.TypeScript.Full.NumberKey
