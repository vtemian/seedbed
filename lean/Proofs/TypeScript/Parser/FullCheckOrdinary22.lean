import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_export_assignment {p0 : Bool} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ExportAssignment p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨56#usize, .Flag p0⟩,
      ⟨10#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_22]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_22, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.flag _) (.cons rfl (.one (.some (.arena (ct h1)))) .nil)))

theorem ordinary_external_module_reference {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ExternalModuleReference p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_22]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_22, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_import_equals_declaration {p0 : NodeId} {p1 : Bool} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ImportEqualsDeclaration p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨45#usize, .Flag p1⟩,
      ⟨54#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_22]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => rfl
    | 3 => simp only [one, Std.bind_ok]; rfl
    | _ + 4 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_22, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.flag _) (.cons rfl (.one (.some (.arena (ct h2)))) .nil))))

theorem ordinary_import_declaration {p0 : Option NodeId} {p1 : NodeId} {p2 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ImportDeclaration p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨50#usize, .One (maybe p0)⟩,
      ⟨51#usize, .One (some (.Arena p1))⟩,
      ⟨52#usize, .Derived⟩,
      ⟨53#usize, .One (maybe p2)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_22]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => exact optional_one_eq 50#usize p0
    | 2 => simp only [one, Std.bind_ok]; rfl
    | 3 => rfl
    | 4 => exact optional_one_eq 53#usize p2
    | _ + 5 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_22, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.derived .attributesAlias) (.cons rfl (.one (ct.optional h2)) .nil)))))

theorem ordinary_export_declaration {p0 : Bool} {p1 : Option NodeId} {p2 : Option NodeId} {p3 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ExportDeclaration p0 p1 p2 p3) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨45#usize, .Flag p0⟩,
      ⟨55#usize, .One (maybe p1)⟩,
      ⟨51#usize, .One (maybe p2)⟩,
      ⟨52#usize, .Derived⟩,
      ⟨53#usize, .One (maybe p3)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_22]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => rfl
    | 2 => exact optional_one_eq 55#usize p1
    | 3 => exact optional_one_eq 51#usize p2
    | 4 => rfl
    | 5 => exact optional_one_eq 53#usize p3
    | _ + 6 => rfl
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.mp tail2
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_22, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.flag _) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (ct.optional h2)) (.cons rfl (.derived .attributesAlias) (.cons rfl (.one (ct.optional h3)) .nil))))))

theorem ordinary_namespace_export_declaration {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .NamespaceExportDeclaration p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_22]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_22, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) .nil))

theorem ordinary_single_parameter {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .SingleParameter p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨3#usize, .One none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨5#usize, .One none⟩,
      ⟨6#usize, .One none⟩,
      ⟨7#usize, .One none⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_22]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | 3 => simp only [one, Std.bind_ok]; rfl
    | 4 => simp only [one, Std.bind_ok]; rfl
    | 5 => simp only [one, Std.bind_ok]; rfl
    | _ + 6 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_22, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one .none) (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one .none) (.cons rfl (.one .none) (.cons rfl (.one .none) .nil))))))

theorem ordinary_decorator {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .Decorator p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_22]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_22, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

end seedbed_typescript.parser.full.check_view
