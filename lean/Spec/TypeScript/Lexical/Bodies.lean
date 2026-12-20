import Spec.TypeScript.Inventory
import Spec.TypeScript.Lexical.Start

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

private def startCase (src : Source) (pos : Nat) :
    Option (Alternative .source_start × Nat) :=
  match sourceStart src pos with
  | .ok (some ⟨.space, span⟩) => some (⟨"bom", by decide⟩, span.stop)
  | .ok (some ⟨.hashbang, span⟩) => some (⟨"hashbang", by decide⟩, span.stop)
  | _ => none

private def spaceCase (src : Source) (pos : Nat) :
    Option (Alternative .white_space × Nat) := do
  let stop ← whiteSpace src pos
  let label : Alternative .white_space :=
    if stop = pos + 1 then ⟨"ascii", by decide⟩ else ⟨"unicode", by decide⟩
  return (label, stop)

private def linePatterns {α : Type} (r : Rule) (rows : List (String × α)) (bytes : α → Source)
    (h : r.alts = group 7 .both (rows.map Prod.fst)) : List (Alternative r × Source) :=
  rows.attach.map fun p =>
    (⟨p.val.1, by
      simp only [h, group, List.map_map]
      exact List.mem_map.mpr ⟨p.val, p.property, rfl⟩⟩, bytes p.val.2)

private def singles := linePatterns .line_terminator lineTerminatorCodes Lexical.utf8 rfl

private def sequences := linePatterns .line_terminator_sequence lineTerminators id rfl

private def lineCase {r : Rule} (patterns : List (Alternative r × Source))
    (read : Source → Nat → Option Nat) (src : Source) (pos : Nat) :
    Option (Alternative r × Nat) := do
  let stop ← read src pos
  let (label, _) ← patterns.find? fun p => matchBytes src pos p.2 == some stop
  return (label, stop)

private def singleLineCase (src : Source) (pos : Nat) :
    Option (Alternative .single_line_comment × Nat) := do
  let some ⟨.lineComment, span⟩ := singleLineComment src pos | none
  return (⟨"slashes", by decide⟩, span.stop)

private def multiLineCase (src : Source) (pos : Nat) :
    Option (Alternative .multi_line_comment × Nat) := do
  let .ok (some ⟨.blockComment _, span⟩) := multiLineComment src pos | none
  return (⟨"block", by decide⟩, span.stop)

def lexicalBodies : List LexicalBody :=
  [⟨.source_character, characterCase, [(⟨"scalar", by decide⟩, [0xEF, 0xBB, 0xBF])],
      by decide +kernel⟩,
   ⟨.utf8_sequence, sequenceCase, sequenceSamples, by decide +kernel⟩,
   ⟨.source_start, startCase,
     [(⟨"bom", by decide⟩, Lexical.utf8 0xFEFF),
      (⟨"hashbang", by decide⟩, [35, 33, 0xC2, 0x85, 120])], by decide +kernel⟩,
   ⟨.white_space, spaceCase,
     [(⟨"ascii", by decide⟩, [9]), (⟨"unicode", by decide⟩, Lexical.utf8 0x200B)], by decide +kernel⟩,
   ⟨.line_terminator, lineCase singles lineTerminator, singles, by decide +kernel⟩,
   ⟨.line_terminator_sequence, lineCase sequences lineTerminatorSequence, sequences, by decide +kernel⟩,
   ⟨.single_line_comment, singleLineCase,
     [(⟨"slashes", by decide⟩, [47, 47, 0, 0xC2, 0x85, 120])], by decide +kernel⟩,
   ⟨.multi_line_comment, multiLineCase,
     [(⟨"block", by decide⟩, [47, 42, 13, 10, 42, 47])], by decide +kernel⟩]

def lexicalAlternatives : List (Rule × String) :=
  lexicalBodies.flatMap fun b => b.samples.map fun p => (b.rule, p.1.val)

theorem lexicalAlternatives_unique : lexicalAlternatives.Nodup := by decide +kernel

example : (lineCase singles lineTerminator [0, 13, 10] 1).map (fun p => (p.1.val, p.2)) =
    some ("cr", 2) := by decide +kernel
example : (lineCase sequences lineTerminatorSequence [0, 13, 10] 1).map (fun p => (p.1.val, p.2)) =
    some ("crlf", 3) := by decide +kernel

example : lexicalBodies.all (fun b => b.samples.all (fun (label, src) =>
    let hit := b.run (0xFF :: src ++ Lexical.utf8 0x2028) 1
    if b.rule = .source_start then hit.isNone else hit == some (label, 1 + src.length))) = true :=
  by decide +kernel

example : startCase [32] 0 = none ∧ startCase [0xEF, 0xBB, 0xBF, 35, 33] 3 = none :=
  by decide +kernel

example : sequenceCase [0, 0xC2] 1 = none ∧ characterCase [0] 1 = none := by decide +kernel

example : singleLineCase [47, 42, 42, 47] 0 = none ∧ multiLineCase [47, 47] 0 = none ∧
    multiLineCase [47, 42, 47] 0 = none := by decide +kernel

end Spec.TypeScript
