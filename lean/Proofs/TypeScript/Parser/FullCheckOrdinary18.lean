import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_jsx_element {p0 : NodeId} {p1 : Items} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxElement p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨92#usize, .One (some (.Arena p0))⟩,
      ⟨93#usize, .Many (some p1)⟩,
      ⟨94#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_18]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [many, Std.bind_ok]; rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_18, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.many (ct.many h1)) (.cons rfl (.one (.some (.arena (ct h2)))) .nil)))

theorem ordinary_jsx_fragment {p0 : NodeId} {p1 : Items} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxFragment p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨99#usize, .One (some (.Arena p0))⟩,
      ⟨93#usize, .Many (some p1)⟩,
      ⟨100#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_18]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [many, Std.bind_ok]; rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_18, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.many (ct.many h1)) (.cons rfl (.one (.some (.arena (ct h2)))) .nil)))

theorem ordinary_jsx_expression {p0 : Option NodeId} {p1 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxExpression p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨3#usize, .One (maybe p0)⟩,
      ⟨10#usize, .One (maybe p1)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_18]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 3#usize p0
    | 1 => exact optional_one_eq 10#usize p1
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_18, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one (ct.optional h1)) .nil))

theorem ordinary_jsx_attributes {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxAttributes p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨96#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_18]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_18, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_jsx_attribute {p0 : NodeId} {p1 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxAttribute p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨7#usize, .One (maybe p1)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_18]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => exact optional_one_eq 7#usize p1
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_18, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (ct.optional h1)) .nil))

theorem ordinary_jsx_spread_attribute {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxSpreadAttribute p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_18]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_18, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_jsx_text {p0 : Bool}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxText p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [⟨58#usize, .Derived⟩,
      ⟨97#usize, .Flag p0⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_18]
    generalize k.val = j
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_18, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.derived .spelling) (.cons rfl (.flag _) .nil))

theorem ordinary_jsx_opening_fragment
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxOpeningFragment) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_18, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

end seedbed_typescript.parser.full.check_view
