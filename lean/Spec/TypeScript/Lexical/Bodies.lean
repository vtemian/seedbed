import Spec.TypeScript.Inventory

namespace Spec.TypeScript

structure LexicalBody where
  rule : Rule
  run : Source → Nat → Option (Alternative rule × Nat)
  samples : List (Alternative rule × Source)
  valid : samples.all (fun (label, src) =>
    !src.isEmpty && run src 0 == some (label, src.length)) = true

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
  [⟨.line_terminator_sequence, lineCase, linePatterns, by decide +kernel⟩]

def lexicalAlternatives : List (Rule × String) :=
  lexicalBodies.flatMap fun b => b.samples.map fun p => (b.rule, p.1.val)

theorem lexicalAlternatives_unique : lexicalAlternatives.Nodup := by decide +kernel

example : (lineCase [0, 13, 10] 1).map (fun p => (p.1.val, p.2)) = some ("crlf", 3) :=
  by decide +kernel

end Spec.TypeScript
