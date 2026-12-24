import Proofs.TypeScript.Parser.FullNamesRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

variable {base : Nat} {flags : Full.Flags} {span : Span} {v : Full.Node}

theorem matches_empty (noName : (v.kind != .identifier) = true) (hc : v.children = [])
    (hb : v.parameterBody = v.completeNames) : Matches base ⟨.Present, .Present⟩ v := by
  have ha : v.completeNames = true := by
    rw [Full.Node.completeNames_eq, hc, Full.Node.presentName, noName]
    rfl
  exact ⟨ha, hb.trans ha⟩

theorem matches_primitive {k : TokenKind}
    (h : Full.keywordNode (Full.primitiveSelect k) span flags = some v) :
    Matches base ⟨.Present, .Present⟩ v := by
  cases hs : Full.primitiveSelect k with
  | none => rw [hs] at h; contradiction
  | some x =>
    rw [hs] at h
    have hm := (Full.primitiveSelect_some.mp hs).1
    simp only [Full.primitiveKeywords, Full.dottedKeywords, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases h <;> exact matches_empty rfl rfl rfl

theorem matches_modifier {k : TokenKind}
    (h : Full.keywordNode (Full.modifierSelect k) span flags = some v) :
    Matches base ⟨.Present, .Present⟩ v := by
  cases hs : Full.modifierSelect k with
  | none => rw [hs] at h; contradiction
  | some x =>
    rw [hs] at h
    have hm := (Full.modifierSelect_some.mp hs).1
    simp only [Full.modifierKeywords, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> cases h <;> exact matches_empty rfl rfl rfl

theorem matches_operator {ops : Option Full.BinaryOp}
    (h : (ops.map fun op => Full.Node.mk span op.kind (by cases op <;> exact .nil) flags) = some v) :
    Matches base ⟨.Present, .Present⟩ v := by
  obtain ⟨op, _, rfl⟩ := Option.map_eq_some_iff.mp h
  cases op <;> exact matches_empty rfl rfl rfl

theorem matches_identifier (start stop : Usize) (flags : Full.Flags) (base : Nat) :
    Matches base ⟨readName start stop, readName start stop⟩
      (.mk ⟨start.val, stop.val⟩ .identifier (.derived .nil) flags) := by
  have good := readName_agrees base start stop
  have okName : Agrees base (readName start stop)
      (Full.Node.mk ⟨start.val, stop.val⟩ .identifier (.derived .nil) flags).completeNames := by
    erw [Full.Node.completeNames_mk]
    simpa [Full.Fields.children] using! good
  exact ⟨okName, okName⟩

theorem matches_missing (start stop : Usize) (flags : Full.Flags) (base : Nat) :
    let child := Full.Node.mk ⟨start.val, stop.val⟩ .identifier (.derived .nil) flags
    Matches base ⟨readName start stop, readName start stop⟩
      (.mk ⟨start.val, stop.val⟩ .typeReference (.child child (.optionalMany none .nil)) flags) := by
  intro child
  have good := (matches_identifier start stop flags base).1
  have he : (Full.Node.mk ⟨start.val, stop.val⟩ .typeReference
      (.child child (.optionalMany none .nil)) flags).completeNames = child.completeNames := by
    erw [Full.Node.completeNames_mk]
    simp [Full.Fields.children]
  have ready := he.symm ▸ good
  exact ⟨ready, ready⟩

end seedbed_typescript.parser.full.names
