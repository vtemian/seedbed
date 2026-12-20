import Spec.TypeScript.Lexical.LegacyEscape
import Spec.TypeScript.Lexical.Run

namespace Spec.TypeScript

def templateHexEnd (src : Source) (pos : Nat) : Nat :=
  runEnd (fun b _ => (hexDigit b).isSome) src pos

def templateBracedEnd (src : Source) (first : Nat) : Nat :=
  let last := templateHexEnd src first
  (matchBytes src last [125]).getD last

def invalidTemplateEnd (src : Source) (pos : Nat) : Option Nat := do
  match legacyEscape src pos with
  | some e => return e.next
  | none =>
    match matchBytes src pos [92, 120] with
    | some start => return templateHexEnd src start
    | none =>
      let start ← matchBytes src pos [92, 117]
      match matchBytes src start [123] with
      | none => return templateHexEnd src start
      | some first => return templateBracedEnd src first

end Spec.TypeScript
