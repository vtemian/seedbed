import Spec.TypeScript.Lexical.LiteralProjection

namespace Spec.TypeScript.Full.NumberKey

def decimalText (n : Nat) : List Nat :=
  (toString n).toList.map Char.toNat

def nearest (a b : Nat) : Nat :=
  let q := a / b
  let twice := a % b * 2
  if twice > b || (twice == b && q % 2 == 1) then q + 1 else q

@[irreducible] def places : Nat := 1074

@[irreducible] def denominator : Nat := 2 ^ places

def roundedUnits (num den : Nat) : Nat :=
  let scaled := num * denominator
  let step := 2 ^ ((scaled / den).log2 - 52)
  nearest scaled (den * step) * step

def ratio (scale : Int) : Nat × Nat :=
  (10 ^ scale.toNat, 10 ^ (-scale).toNat)

@[irreducible] def candidate (units : Nat) (scale : Int) : Option Nat := do
  let (num, den) := ratio scale
  let top := units * den
  let bottom := denominator * num
  let best := nearest top bottom
  if roundedUnits (best * num) den == units then return best
  let other := if best * bottom > top then best - 1 else best + 1
  guard (roundedUnits (other * num) den == units)
  return other

def closest (units : Nat) (scale : Int) : Nat :=
  let (num, den) := ratio scale
  nearest (units * den) (denominator * num)

def search (attempt : Int → Option Nat) (fallback : Int → Nat) : Nat → Int → Nat × Int
  | 0, scale => (fallback scale, scale)
  | fuel + 1, scale =>
    match attempt scale with
    | some rounded => (rounded, scale)
    | none => search attempt fallback fuel (scale - 1)

def shortest (units fuel : Nat) (scale : Int) : Nat × Int :=
  search (candidate units) (closest units) fuel scale

def render (value : Nat) (scale : Int) : List Nat :=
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

def ceiling : Nat := 2098

def magnitude (n : Nat) : Int := Int.ofNat (decimalText n).length

def guess (units : Nat) : Int := magnitude units - magnitude denominator

def leading (units : Nat) : Int :=
  if units * (ratio (guess units)).2 < denominator * (ratio (guess units)).1 then guess units - 1
  else guess units

def writtenBelow (limit units : Nat) : List Nat :=
  if units = 0 then [48]
  else if limit ≤ units then [73, 110, 102, 105, 110, 105, 116, 121]
  else
    let found := shortest units 16 (leading units)
    render found.1 found.2

def written (units : Nat) : List Nat := writtenBelow (2 ^ ceiling) units

def decimalKey (num den : Nat) : List Nat :=
  written (roundedUnits num den)

def readDigits (base cap : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun n d => min cap (n * base + (hexDigit d).getD 0)) 0

def signedExponent (bound : Nat) : List Nat → Int
  | 45 :: rest => -(Int.ofNat (readDigits 10 bound rest))
  | 43 :: rest => Int.ofNat (readDigits 10 bound rest)
  | rest => Int.ofNat (readDigits 10 bound rest)

def precision : Nat := 1100

def decimal (raw : List Nat) : List Nat :=
  let (body, exp) := raw.span (fun b => b != 69 && b != 101)
  let (whole, fraction) := body.span (· != 46)
  let digits := (whole ++ fraction.drop 1).dropWhile (· == 48)
  let power := signedExponent (raw.length + 400) (exp.drop 1) - Int.ofNat (fraction.length - 1)
  let position := power + Int.ofNat digits.length
  if digits.isEmpty || position < -323 then [48]
  else if position > 309 then [73, 110, 102, 105, 110, 105, 116, 121]
  else
    let (front, tail) := digits.splitAt precision
    let significant := if tail.any (· != 48) then front ++ [49] else front
    let (a, b) := ratio (position - Int.ofNat significant.length)
    decimalKey (readDigits 10 (16 ^ (precision + 1)) significant * a) b

def widest : Nat := 1024

def read (src : Source) (span : Span) : Option (List Nat) :=
  (replayNumber src span).map fun info =>
    let raw := (span.bytes src).filter (· != 95)
    if info.radix == .decimal then decimal raw
    else decimalKey (readDigits info.radix.base (2 ^ widest) (raw.drop 2)) 1

theorem read_lexical {src : Source} {span : Span} :
    (read src span).isSome = (replayNumber src span).isSome := by
  unfold read
  cases replayNumber src span <;> rfl

example : nearest 5 2 = 2 ∧ nearest 7 2 = 4 := by decide
example : read [48, 120, 70] ⟨0, 3⟩ = some [49, 53] := by decide +kernel
example : read [49, 46, 48] ⟨0, 3⟩ = some [49] := by decide +kernel

end Spec.TypeScript.Full.NumberKey
