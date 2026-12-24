import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_jsx_closing_fragment
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxClosingFragment) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_19, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_jsx_namespaced_name {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxNamespacedName p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨98#usize, .One (some (.Arena p0))⟩,
      ⟨4#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_19]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_19, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_property_access_expression {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .PropertyAccessExpression p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨11#usize, .One none⟩,
      ⟨4#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_19]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_19, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one .none) (.cons rfl (.one (.some (.arena (ct h1)))) .nil)))

theorem ordinary_element_access_expression {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ElementAccessExpression p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨11#usize, .One none⟩,
      ⟨16#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_19]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_19, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one .none) (.cons rfl (.one (.some (.arena (ct h1)))) .nil)))

theorem ordinary_question_dot_token
    (d : Decoded src x i raw v)
    (form : raw.kind = .QuestionDotToken) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_19, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_non_null_expression {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .NonNullExpression p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_19]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_19, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_class_declaration {p0 : Option NodeId} {p1 : Option Items} {p2 : Option Items} {p3 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ClassDeclaration p0 p1 p2 p3) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (maybe p0)⟩,
      ⟨19#usize, .Many p1⟩,
      ⟨67#usize, .Many p2⟩,
      ⟨8#usize, .Many (some p3)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_19]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => exact optional_one_eq 4#usize p0
    | 2 => exact optional_many_eq 19#usize p1
    | 3 => exact optional_many_eq 67#usize p2
    | 4 => simp only [many, Std.bind_ok]; rfl
    | _ + 5 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, tail3⟩ := Option.bind_eq_some_iff.mp tail2
  cases tail3
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_19, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (ct.optional h0)) (.cons rfl (ct.optMany h1) (.cons rfl (ct.optMany h2) (.cons rfl (.many (ct.many h3)) .nil)))))

end seedbed_typescript.parser.full.check_view
