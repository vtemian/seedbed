import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_tuple_type {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .TupleType p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨47#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_14]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_14, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_intersection_type {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .IntersectionType p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨69#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_14]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_14, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_union_type {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .UnionType p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨69#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_14]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_14, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_type_literal {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .TypeLiteral p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨8#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_14]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_14, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_method_signature {p0 : NodeId} {p1 : Option NodeId} {p2 : Option Items} {p3 : Items} {p4 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .MethodSignature p0 p1 p2 p3 p4) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨5#usize, .One (maybe p1)⟩,
      ⟨19#usize, .Many p2⟩,
      ⟨20#usize, .Many (some p3)⟩,
      ⟨6#usize, .One (maybe p4)⟩,
      ⟨12#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_14]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 5#usize p1
    | 3 => exact optional_many_eq 19#usize p2
    | 4 => simp only [many, Std.bind_ok]; rfl
    | 5 => exact optional_one_eq 6#usize p4
    | 6 => rfl
    | _ + 7 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, tail3⟩ := Option.bind_eq_some_iff.mp tail2
  obtain ⟨_, h4, tail4⟩ := Option.bind_eq_some_iff.mp tail3
  cases tail4
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_14, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (ct.optional h1)) (.cons rfl (ct.optMany h2) (.cons rfl (.many (ct.many h3)) (.cons rfl (.one (ct.optional h4)) (.cons rfl (.derived .absent) .nil)))))))

theorem ordinary_property_signature {p0 : NodeId} {p1 : Option NodeId} {p2 : Option NodeId} {p3 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .PropertySignature p0 p1 p2 p3) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨5#usize, .One (maybe p1)⟩,
      ⟨6#usize, .One (maybe p2)⟩,
      ⟨7#usize, .One (maybe p3)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_14]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 5#usize p1
    | 3 => exact optional_one_eq 6#usize p2
    | 4 => exact optional_one_eq 7#usize p3
    | _ + 5 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, tail3⟩ := Option.bind_eq_some_iff.mp tail2
  cases tail3
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_14, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (ct.optional h2)) (.cons rfl (.one (ct.optional h3)) .nil)))))

theorem ordinary_array_binding_pattern {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ArrayBindingPattern p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨47#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_14]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_14, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_object_binding_pattern {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ObjectBindingPattern p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨47#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_14]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_14, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

end seedbed_typescript.parser.full.check_view
