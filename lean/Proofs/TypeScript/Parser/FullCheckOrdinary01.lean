import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_import_type {p0 : NodeId} {p1 : Option NodeId} {p2 : Option NodeId} {p3 : Option Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ImportType p0 p1 p2 p3) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨75#usize, .One (some (.Arena p0))⟩,
      ⟨53#usize, .One (maybe p1)⟩,
      ⟨76#usize, .One (maybe p2)⟩,
      ⟨12#usize, .Many p3⟩,
      ⟨18#usize, .Flag false⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_1]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => exact optional_one_eq 53#usize p1
    | 2 => exact optional_one_eq 76#usize p2
    | 3 => exact optional_many_eq 12#usize p3
    | 4 => rfl
    | _ + 5 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.mp tail2
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_1, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (ct.optional h2)) (.cons rfl (ct.optMany h3) (.cons rfl (.flag _) .nil)))))

theorem ordinary_mapped_type {p0 : Option NodeId} {p1 : NodeId} {p2 : Option NodeId} {p3 : Option NodeId} {p4 : Option NodeId} {p5 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .MappedType p0 p1 p2 p3 p4 p5) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨90#usize, .One (maybe p0)⟩,
      ⟨82#usize, .One (some (.Arena p1))⟩,
      ⟨91#usize, .One (maybe p2)⟩,
      ⟨5#usize, .One (maybe p3)⟩,
      ⟨6#usize, .One (maybe p4)⟩,
      ⟨8#usize, .Many (some p5)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_1]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 90#usize p0
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 91#usize p2
    | 3 => exact optional_one_eq 5#usize p3
    | 4 => exact optional_one_eq 6#usize p4
    | 5 => simp only [many, Std.bind_ok]; rfl
    | _ + 6 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, tail3⟩ := Option.bind_eq_some_iff.mp tail2
  obtain ⟨_, h4, tail4⟩ := Option.bind_eq_some_iff.mp tail3
  obtain ⟨_, h5, rfl⟩ := Option.map_eq_some_iff.mp tail4
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_1, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one (ct.optional h2)) (.cons rfl (.one (ct.optional h3)) (.cons rfl (.one (ct.optional h4)) (.cons rfl (.many (ct.many h5)) .nil))))))

theorem ordinary_type_predicate {p0 : Option NodeId} {p1 : NodeId} {p2 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .TypePredicate p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨70#usize, .One (maybe p0)⟩,
      ⟨71#usize, .One (some (.Arena p1))⟩,
      ⟨6#usize, .One (maybe p2)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_1]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 70#usize p0
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 6#usize p2
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_1, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one (ct.optional h2)) .nil)))

theorem ordinary_js_doc_function_type {p0 : Items} {p1 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsDocFunctionType p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨20#usize, .Many (some p0)⟩,
      ⟨6#usize, .One (maybe p1)⟩,
      ⟨12#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_1]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => exact optional_one_eq 6#usize p1
    | 2 => rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_1, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.derived .absent) .nil)))

theorem ordinary_js_doc_parameter {p0 : Option NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsDocParameter p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨3#usize, .One none⟩,
      ⟨4#usize, .One (maybe p0)⟩,
      ⟨5#usize, .One none⟩,
      ⟨6#usize, .One (some (.Arena p1))⟩,
      ⟨7#usize, .One none⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_1]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 4#usize p0
    | 3 => simp only [one, Std.bind_ok]; rfl
    | 4 => simp only [one, Std.bind_ok]; rfl
    | 5 => simp only [one, Std.bind_ok]; rfl
    | _ + 6 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_1, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one .none) (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one .none) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one .none) .nil))))))

end seedbed_typescript.parser.full.check_view
