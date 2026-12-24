import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_jsx_closing_element {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxClosingElement p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨95#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_21]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_21, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_import_specifier {p0 : Bool} {p1 : Option NodeId} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ImportSpecifier p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨45#usize, .Flag p0⟩,
      ⟨46#usize, .One (maybe p1)⟩,
      ⟨4#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_21]
    generalize k.val = j
    match j with
    | 0 => rfl
    | 1 => exact optional_one_eq 46#usize p1
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_21, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.flag _) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (.some (.arena (ct h2)))) .nil)))

theorem ordinary_export_specifier {p0 : Bool} {p1 : Option NodeId} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ExportSpecifier p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨45#usize, .Flag p0⟩,
      ⟨46#usize, .One (maybe p1)⟩,
      ⟨4#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_21]
    generalize k.val = j
    match j with
    | 0 => rfl
    | 1 => exact optional_one_eq 46#usize p1
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_21, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.flag _) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (.some (.arena (ct h2)))) .nil)))

theorem ordinary_named_imports {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .NamedImports p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨47#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_21]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_21, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_named_exports {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .NamedExports p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨47#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_21]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_21, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_import_clause {p0 : ImportPhase} {p1 : Option NodeId} {p2 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ImportClause p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨45#usize, .Flag (match p0 with | .TypeOnly => true | _ => false)⟩,
      ⟨48#usize, .Token (match p0 with | .Ordinary => none | .TypeOnly => some .KwType | .Deferred => some .KwDefer)⟩,
      ⟨4#usize, .One (maybe p1)⟩,
      ⟨49#usize, .One (maybe p2)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_21]
    generalize k.val = j
    match j with
    | 0 => cases p0 <;> rfl
    | 1 => cases p0 <;> rfl
    | 2 => exact optional_one_eq 4#usize p1
    | 3 => exact optional_one_eq 49#usize p2
    | _ + 4 => rfl
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  cases p0
  all_goals
    refine direct_intro rows ?_ ?_
    · simp only [ordinary, layouts.ordinary, layouts.ordinary_21, form, context, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact (.cons rfl (.flag _) (.cons rfl (.token _) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (ct.optional h2)) .nil))))

theorem ordinary_namespace_import {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .NamespaceImport p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨4#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_21]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_21, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_namespace_export {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .NamespaceExport p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨4#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_21]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_21, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

end seedbed_typescript.parser.full.check_view
