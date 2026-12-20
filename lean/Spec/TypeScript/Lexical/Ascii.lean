namespace Spec.TypeScript.Initial

def nameStart (b : Nat) : Bool :=
  b == 36 || b == 95 || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

def digit (b : Nat) : Bool := 48 ≤ b && b ≤ 57

def namePart (b : Nat) : Bool := nameStart b || digit b

end Spec.TypeScript.Initial
