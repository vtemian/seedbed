import Spec.TypeScript.Inventory
import Spec.TypeScript.Lexical.Utf8

namespace Spec.TypeScript

structure LexicalBody where
  rule : Rule
  run : Source → Nat → Option (Alternative rule × Nat)
  samples : List (Alternative rule × Source)
  valid : samples.all (fun (label, src) =>
    !src.isEmpty && run src 0 == some (label, src.length)) = true

private def characterCase (src : Source) (pos : Nat) :
    Option (Alternative .source_character × Nat) :=
  match sourceCharacter src pos with
  | .scalar _ next => some (⟨"scalar", by decide⟩, next)
  | .eof | .error _ => none

private def sequenceCase (src : Source) (pos : Nat) :
    Option (Alternative .utf8_sequence × Nat) := do
  let (_, width) ← utf8Sequence src pos
  let label : Alternative .utf8_sequence ← match width with
    | 1 => some ⟨"ascii", by decide⟩
    | 2 => some ⟨"two_byte", by decide⟩
    | 3 => some ⟨"three_byte", by decide⟩
    | 4 => some ⟨"four_byte", by decide⟩
    | _ => none
  return (label, pos + width)

private def sequenceSamples : List (Alternative .utf8_sequence × Source) :=
  [(⟨"ascii", by decide⟩, [0]),
   (⟨"two_byte", by decide⟩, [0xC2, 0x80]),
   (⟨"three_byte", by decide⟩, [0xE2, 0x80, 0xA8]),
   (⟨"four_byte", by decide⟩, [0xF4, 0x8F, 0xBF, 0xBF])]

private def linePatterns : List (Alternative .line_terminator_sequence × Source) :=
  lineTerminators.attach.map fun p =>
    (⟨p.val.1, by
      simp only [Rule.alts, group, List.map_map]
      exact List.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩, p.val.2)

private def lineCase (src : Source) (pos : Nat) :
    Option (Alternative .line_terminator_sequence × Nat) := do
  let stop ← lineTerminatorSequence src pos
  let (label, _) ← linePatterns.find? fun p => matchBytes src pos p.2 == some stop
  return (label, stop)

def lexicalBodies : List LexicalBody :=
  [⟨.source_character, characterCase, [(⟨"scalar", by decide⟩, [0xEF, 0xBB, 0xBF])],
      by decide +kernel⟩,
   ⟨.utf8_sequence, sequenceCase, sequenceSamples, by decide +kernel⟩,
   ⟨.line_terminator_sequence, lineCase, linePatterns, by decide +kernel⟩]

def lexicalAlternatives : List (Rule × String) :=
  lexicalBodies.flatMap fun b => b.samples.map fun p => (b.rule, p.1.val)

theorem lexicalAlternatives_unique : lexicalAlternatives.Nodup := by decide +kernel

example : (lineCase [0, 13, 10] 1).map (fun p => (p.1.val, p.2)) = some ("crlf", 3) :=
  by decide +kernel

example : lexicalBodies.all (fun b => b.samples.all (fun (label, src) =>
    b.run (0xFF :: src ++ [0xFF]) 1 == some (label, 1 + src.length))) = true := by decide +kernel

example : sequenceCase [0, 0xC2] 1 = none ∧ characterCase [0] 1 = none := by decide +kernel

end Spec.TypeScript
