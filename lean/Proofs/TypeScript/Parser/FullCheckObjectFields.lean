import Proofs.TypeScript.Parser.FullCheckDispatch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}
variable {mods : Option Items} {a : ObjectField}

inductive ObjectForm (kind : Kind) (a : ObjectField) : Prop
  | normal {m key} (form : kind = .PropertyAssignment m a key)
  | short {m eq key} (form : kind = .ShorthandPropertyAssignment m a eq key)
  | method {m star body} (form : kind = .MethodDeclaration m star a body)

theorem object_marks (d : Decoded src x i raw v) (kind : ObjectForm raw.kind a) :
    Child src x (ghost i 4#usize a.question) (objectQuestion raw.context a.question) ∧
    Child src x (ghost i 5#usize a.bang) (objectBang raw.context a.bang) := by
  constructor
  · unfold objectQuestion
    apply synthetic_token d (by decide)
    intro s eq
    refine ⟨rfl, ?_⟩
    cases kind with
    | normal form | short form | method form =>
      simp [part.virtual_header, form, eq, part.leaf, check_view.context]
      exact ⟨rfl, rfl, rfl⟩
  · unfold objectBang
    apply synthetic_token d (by decide)
    intro s eq
    refine ⟨rfl, ?_⟩
    cases kind with
    | normal form | short form | method form =>
      simp [part.virtual_header, form, eq, part.leaf, check_view.context]
      exact ⟨rfl, rfl, rfl⟩

theorem object_value (d : Decoded src x i raw v) {value : NodeId}
    (form : raw.kind = .PropertyAssignment mods a value) : Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveObjectValue at read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, finish⟩ := Option.bind_eq_some_iff.mp rc
  cases finish
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  obtain ⟨q, bang⟩ := object_marks d (.normal form)
  constructor
  · simp [part.direct_header, form, part.info, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.object.read, part.object.key, borrowed_eq,
    virtual_child_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => simp [many]; exact .cell rfl (ct.optMany hb)
  | 1 => simp [one]; exact .cell rfl (.one (.some (.arena (ct hc))))
  | 2 => simp [one]; exact .cell rfl (.one q)
  | 3 => simp [one]; exact .cell rfl (.one bang)
  | 4 => simp [one]; exact .cell rfl (.one (.some (.arena (ct he))))
  | _ + 5 => exact (WP.spec_ok _).mpr .endOfSlots

theorem short_value (d : Decoded src x i raw v) {eq : Option text.Span} {value : Option NodeId}
    (form : raw.kind = .ShorthandPropertyAssignment mods a eq value) : Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveShortValue at read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, finish⟩ := Option.bind_eq_some_iff.mp rc
  cases finish
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  obtain ⟨q, bang⟩ := object_marks d (.short form)
  have equals : Child src x (ghost i 6#usize eq) (objectEqual raw.context eq) := by
    unfold objectEqual
    apply synthetic_token d (by decide)
    intro s hs
    refine ⟨rfl, ?_⟩
    simp [part.virtual_header, form, hs, part.leaf, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  constructor
  · simp [part.direct_header, form, part.info, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.object.read, part.object.key, borrowed_eq,
    handle_eq, virtual_child_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => simp [many]; exact .cell rfl (ct.optMany hb)
  | 1 => simp [one]; exact .cell rfl (.one (.some (.arena (ct hc))))
  | 2 => simp [one]; exact .cell rfl (.one q)
  | 3 => simp [one]; exact .cell rfl (.one bang)
  | 4 => simp [one]; exact .cell rfl (.one equals)
  | 5 => simp [one]; exact .cell rfl (.one (ct.optional he))
  | _ + 6 => exact (WP.spec_ok _).mpr .endOfSlots

theorem class_property (d : Decoded src x i raw v) {key : NodeId} {q : Option text.Span}
    {bang ty init : Option NodeId} (form : raw.kind = .PropertyDeclaration key q bang ty init) :
    Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveClassField at read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rc
  obtain ⟨f, hf, finish⟩ := Option.bind_eq_some_iff.mp re
  cases finish
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have mark : Child src x (ghost i 4#usize q) (objectQuestion raw.context q) := by
    unfold objectQuestion
    apply synthetic_token d (by decide)
    intro s hs
    refine ⟨rfl, ?_⟩
    simp [part.virtual_header, form, hs, part.leaf, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  constructor
  · simp [part.direct_header, form, part.info, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.object.read, handle_eq, virtual_child_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => simp [many]; exact .cell rfl .absent
  | 1 => simp [one]; exact .cell rfl (.one (.some (.arena (ct hb))))
  | 2 => simp [one]; exact .cell rfl (.one mark)
  | 3 => simp [one]; exact .cell rfl (.one (ct.optional hc))
  | 4 => simp [one]; exact .cell rfl (.one (ct.optional he))
  | 5 => simp [one]; exact .cell rfl (.one (ct.optional hf))
  | _ + 6 => exact (WP.spec_ok _).mpr .endOfSlots

end seedbed_typescript.parser.full.check_view
