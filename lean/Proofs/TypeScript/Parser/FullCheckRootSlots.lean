import Proofs.TypeScript.Parser.FullCheckPayload
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile}

theorem source_fields {n : Full.Node} (tree : x.tree src = some n) :
    FieldsOk src x .Source n := by
  obtain ⟨statements, read, rfl⟩ := Option.map_eq_some_iff.mp tree
  have refs : CoversIds src x (decode src x.parser.nodes.val) := fun {_ _} a => a
  intro k
  rw [field]
  generalize k.val = i
  cases i with
  | zero =>
    simp only [SourceFile.statements, many, Std.bind_ok, WP.spec_ok]
    exact .cell rfl (.many (refs.many read))
  | succ i =>
    cases i with
    | zero =>
      simp only [one, Std.bind_ok, WP.spec_ok]
      exact .cell rfl (.one (.some .eof))
    | succ i => exact (WP.spec_ok _).mpr .endOfSlots

theorem eof_fields (src : Source) (x : SourceFile) :
    FieldsOk src x .Eof (eofNode x) := by
  intro k
  rw [field, WP.spec_ok]
  change Read src x none ([] : List Cell)[k.val]?
  rw [List.getElem?_nil]
  exact .endOfSlots

theorem identifier_spec (src : Source) (x : SourceFile) (k : Usize) :
    identifier k ⦃ r => Read src x r
      ([⟨"escapedText", .derived .identifier⟩] : List Cell)[k.val]? ⦄ := by
  unfold identifier
  split
  · rw [show k.val = 0 by scalar_tac, WP.spec_ok]
    exact .cell rfl (.derived .identifier)
  · rw [List.getElem?_eq_none (by simp; scalar_tac), WP.spec_ok]
    exact .endOfSlots

theorem parameter_spec {key : Handle} {ident : Full.Node} {ty : Option NodeId}
    {annotation : Option Full.Node}
    (hk : Rep src x key ident) (ht : Child src x (maybe ty) annotation) (k : Usize) :
    parameter key ty k ⦃ r => Read src x r
      ([⟨"modifiers", .many none⟩, ⟨"dotDotDotToken", .one none⟩,
        ⟨"name", .one (some ident)⟩, ⟨"questionToken", .one none⟩, ⟨"type", .one annotation⟩,
        ⟨"initializer", .one none⟩] : List Cell)[k.val]? ⦄ := by
  rw [parameter]
  generalize k.val = i
  cases i
  · simp only [many, Std.bind_ok, WP.spec_ok]
    exact .cell rfl .absent
  rename_i i
  cases i
  · simp only [one, Std.bind_ok, WP.spec_ok]
    exact .cell rfl (.one .none)
  rename_i i
  cases i
  · simp only [one, Std.bind_ok, WP.spec_ok]
    exact .cell rfl (.one (.some hk))
  rename_i i
  cases i
  · simp only [one, Std.bind_ok, WP.spec_ok]
    exact .cell rfl (.one .none)
  rename_i i
  cases i
  · simp only [handle_eq, one, Std.bind_ok, WP.spec_ok]
    exact .cell rfl (.one ht)
  rename_i i
  cases i
  · simp only [one, Std.bind_ok, WP.spec_ok]
    exact .cell rfl (.one .none)
  · exact (WP.spec_ok _).mpr .endOfSlots

end seedbed_typescript.parser.full.check_view
