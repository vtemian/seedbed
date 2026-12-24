import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_literal_type {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .LiteralType p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨66#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_5]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_5, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_array_type {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ArrayType p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨85#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_5]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_5, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_indexed_access_type {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .IndexedAccessType p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨86#usize, .One (some (.Arena p0))⟩,
      ⟨87#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_5]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_5, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_js_doc_nullable_type {p0 : NodeId} {p1 : Bool}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsDocNullableType p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨6#usize, .One (some (.Arena p0))⟩,
      ⟨89#usize, .Flag p1⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_5]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_5, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.flag _) .nil))

theorem ordinary_optional_type {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .OptionalType p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨6#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_5]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_5, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_rest_type {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .RestType p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨6#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_5]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_5, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_named_tuple_member {p0 : Option NodeId} {p1 : NodeId} {p2 : Option NodeId} {p3 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .NamedTupleMember p0 p1 p2 p3) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨3#usize, .One (maybe p0)⟩,
      ⟨4#usize, .One (some (.Arena p1))⟩,
      ⟨5#usize, .One (maybe p2)⟩,
      ⟨6#usize, .One (some (.Arena p3))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_5]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 3#usize p0
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 5#usize p2
    | 3 => simp only [one, Std.bind_ok]; rfl
    | _ + 4 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.mp tail2
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_5, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one (ct.optional h2)) (.cons rfl (.one (.some (.arena (ct h3)))) .nil))))

theorem ordinary_js_doc_non_nullable_type {p0 : NodeId} {p1 : Bool}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsDocNonNullableType p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨6#usize, .One (some (.Arena p0))⟩,
      ⟨89#usize, .Flag p1⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_5]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_5, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.flag _) .nil))

end seedbed_typescript.parser.full.check_view
