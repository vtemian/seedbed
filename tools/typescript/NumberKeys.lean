import Spec.TypeScript.Full.NumberKey

open Spec.TypeScript

def main : IO Unit := do
  for line in ← (← IO.getStdin).lines do
    let src := line.toList.map Char.toNat
    let some key := Full.NumberKey.read src ⟨0, src.length⟩ | throw (IO.userError line)
    IO.println (String.ofList (key.map Char.ofNat))
