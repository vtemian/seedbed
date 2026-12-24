import Spec.TypeScript.Full.Grammar

open Spec.TypeScript Spec.TypeScript.Full

def measureAngles (label : String) (mode : Mode) (n : Nat) (text : String) (accepted : Bool) : IO Unit := do
  let src := Initial.ascii text
  let start ← IO.monoNanosNow
  let answer := Initial.run grammar src (ranks.fuel src) .assignment_expression (.root mode) 0
  let (success, count) ← match answer with
    | .hit _ stop tr => pure (stop == src.length, tr.tokens.length)
    | .fail (.syntaxError _) => pure (false, 0)
    | .fail .miss => pure (false, 0)
    | _ => throw (IO.userError s!"unexpected outcome {label} {n}")
  let elapsed := (← IO.monoNanosNow) - start
  unless success == accepted do throw (IO.userError s!"unexpected answer {label} {n}")
  IO.println s!"{label} {n} {src.length} {count} {elapsed/1000}"

def main : IO Unit := do
  IO.println "case n bytes tokens us"
  for n in [1, 2, 4, 8, 16, 32] do
    let tags := String.join (List.replicate n "<A>")
    let arrows := String.join (List.replicate n "<T,>(x:T)=>")
    let less := String.join (List.replicate n "<")
    measureAngles "less-ts" .ts n less false
    measureAngles "less-tsx" .tsx n less false
    measureAngles "unclosed" .tsx n tags false
    measureAngles "arrows-ts" .ts n (arrows ++ "x") true
    measureAngles "arrows-tsx" .tsx n (arrows ++ "<A/>") true
