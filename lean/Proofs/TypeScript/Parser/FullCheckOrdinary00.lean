import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_identifier
    (d : Decoded src x i raw v)
    (form : raw.kind = .Identifier) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [⟨9#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_0]
    generalize k.val = j
    match j with
    | 0 => rfl
    | _ + 1 => rfl
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_0, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.derived .identifier) .nil)

theorem ordinary_private_identifier
    (d : Decoded src x i raw v)
    (form : raw.kind = .PrivateIdentifier) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [⟨9#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_0]
    generalize k.val = j
    match j with
    | 0 => rfl
    | _ + 1 => rfl
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_0, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.derived .identifier) .nil)

theorem ordinary_this_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .ThisKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_0, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_intrinsic_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .IntrinsicKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_0, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_this_type
    (d : Decoded src x i raw v)
    (form : raw.kind = .ThisType) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_0, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_asserts_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .AssertsKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_0, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_import_attribute {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ImportAttribute p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨77#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_0]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_0, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_import_attributes {p0 : Bool} {p1 : Items} {p2 : Bool}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ImportAttributes p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨68#usize, .Token (some (if p0 then .KwAssert else .KwWith))⟩,
      ⟨47#usize, .Many (some p1)⟩,
      ⟨29#usize, .Flag p2⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_0]
    generalize k.val = j
    match j with
    | 0 => cases p0 <;> rfl
    | 1 => simp only [many, Std.bind_ok]; rfl
    | 2 => rfl
    | _ + 3 => rfl
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp result
  cases p0
  all_goals
    refine direct_intro rows ?_ ?_
    · simp only [ordinary, layouts.ordinary, layouts.ordinary_0, form, context, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact (.cons rfl (.token _) (.cons rfl (.many (ct.many h1)) (.cons rfl (.flag _) .nil)))

end seedbed_typescript.parser.full.check_view
