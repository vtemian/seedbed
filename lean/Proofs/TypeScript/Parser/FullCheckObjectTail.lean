import Proofs.TypeScript.Parser.FullCheckObjectFields
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}
variable {mods : Option Items} {body : ObjectBody}

theorem method_fields (d : Decoded src x i raw v) {a : ObjectField} {span : Option text.Span}
    (form : raw.kind = .MethodDeclaration mods span a body) : Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveObjectMethod at read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rc
  obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨g, hg, rg⟩ := Option.bind_eq_some_iff.mp rf
  obtain ⟨h, hh, finish⟩ := Option.bind_eq_some_iff.mp rg
  cases finish
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  obtain ⟨q, bang⟩ := object_marks d (.method form)
  have star : Child src x (ghost i 3#usize span) (functionStar raw.context span) := by
    unfold functionStar
    apply synthetic_token d (by decide)
    intro s eq
    refine ⟨rfl, ?_⟩
    simp [part.virtual_header, form, eq, part.leaf, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  constructor
  · simp [part.direct_header, form, part.info, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.object.read, part.object.tail, borrowed_eq,
    handle_eq, virtual_child_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => simp [many]; exact .cell rfl (ct.optMany hb)
  | 1 => simp [one]; exact .cell rfl (.one star)
  | 2 => simp [one]; exact .cell rfl (.one (.some (.arena (ct hc))))
  | 3 => simp [one]; exact .cell rfl (.one q)
  | 4 => simp [one]; exact .cell rfl (.one bang)
  | 5 => simp [many]; exact .cell rfl (ct.optMany he)
  | 6 => simp [many]; exact .cell rfl (.many (ct.many hf))
  | 7 => simp [one]; exact .cell rfl (.one (ct.optional hg))
  | 8 => simp [one]; exact .cell rfl (.one (ct.optional hh))
  | 9 => simp [part.derived]; exact .cell rfl (.derived .absent)
  | _ + 10 => exact (WP.spec_ok _).mpr .endOfSlots

theorem accessor_fields (d : Decoded src x i raw v) {key : NodeId}
    (either : raw.kind = .ValueGetter mods key body ∨ raw.kind = .ValueSetter mods key body) :
    Inline src x i raw v := by
  have hit := d.result
  rcases either with form | form
  all_goals
    simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at hit
    obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
    unfold resolveValueAccessor at read
    obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
    obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rc
    obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
    obtain ⟨g, hg, rg⟩ := Option.bind_eq_some_iff.mp rf
    obtain ⟨h, hh, finish⟩ := Option.bind_eq_some_iff.mp rg
    cases finish
    have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
    constructor
    · simp [part.direct_header, form, part.info, check_view.context]
      exact ⟨rfl, rfl, rfl⟩
    intro k
    simp only [part.inline_field, form, part.object.read, part.object.tail, borrowed_eq,
      handle_eq, Std.bind_ok]
    generalize k.val = j
    match j with
    | 0 => simp [many]; exact .cell rfl (ct.optMany hb)
    | 1 => simp [one]; exact .cell rfl (.one (.some (.arena (ct hc))))
    | 2 => simp [many]; exact .cell rfl (ct.optMany he)
    | 3 => simp [many]; exact .cell rfl (.many (ct.many hf))
    | 4 => simp [one]; exact .cell rfl (.one (ct.optional hg))
    | 5 => simp [one]; exact .cell rfl (.one (ct.optional hh))
    | 6 => simp [part.derived]; exact .cell rfl (.derived .absent)
    | _ + 7 => exact (WP.spec_ok _).mpr .endOfSlots

theorem constructor_fields (d : Decoded src x i raw v)
    (form : raw.kind = .Constructor body) : Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveConstructor at read
  obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨g, hg, rg⟩ := Option.bind_eq_some_iff.mp rf
  obtain ⟨h, hh, finish⟩ := Option.bind_eq_some_iff.mp rg
  cases finish
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  constructor
  · simp [part.direct_header, form, part.info, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.object.read, part.object.tail, borrowed_eq,
    handle_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => simp [many]; exact .cell rfl .absent
  | 1 => simp [many]; exact .cell rfl (ct.optMany he)
  | 2 => simp [many]; exact .cell rfl (.many (ct.many hf))
  | 3 => simp [one]; exact .cell rfl (.one (ct.optional hg))
  | 4 => simp [one]; exact .cell rfl (.one (ct.optional hh))
  | 5 => simp [part.derived]; exact .cell rfl (.derived .absent)
  | _ + 6 => exact (WP.spec_ok _).mpr .endOfSlots

end seedbed_typescript.parser.full.check_view
