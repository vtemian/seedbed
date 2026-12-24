import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_block {p0 : Items} {p1 : Bool}
    (d : Decoded src x i raw v)
    (form : raw.kind = .Block p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨0#usize, .Many (some p0)⟩,
      ⟨29#usize, .Flag p1⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_13]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_13, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) (.cons rfl (.flag _) .nil))

theorem ordinary_array_literal_expression {p0 : Items} {p1 : Bool}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ArrayLiteralExpression p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨47#usize, .Many (some p0)⟩,
      ⟨29#usize, .Flag p1⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_13]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_13, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) (.cons rfl (.flag _) .nil))

theorem ordinary_object_literal_expression {p0 : Items} {p1 : Bool}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ObjectLiteralExpression p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨96#usize, .Many (some p0)⟩,
      ⟨29#usize, .Flag p1⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_13]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_13, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) (.cons rfl (.flag _) .nil))

end seedbed_typescript.parser.full.check_view
