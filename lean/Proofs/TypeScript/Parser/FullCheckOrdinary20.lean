import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_class_expression {p0 : Option Items} {p1 : Option NodeId} {p2 : Option Items} {p3 : Option Items} {p4 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ClassExpression p0 p1 p2 p3 p4) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many p0⟩,
      ⟨4#usize, .One (maybe p1)⟩,
      ⟨19#usize, .Many p2⟩,
      ⟨67#usize, .Many p3⟩,
      ⟨8#usize, .Many (some p4)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_20]
    generalize k.val = j
    match j with
    | 0 => exact optional_many_eq 2#usize p0
    | 1 => exact optional_one_eq 4#usize p1
    | 2 => exact optional_many_eq 19#usize p2
    | 3 => exact optional_many_eq 67#usize p3
    | 4 => simp only [many, Std.bind_ok]; rfl
    | _ + 5 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, tail3⟩ := Option.bind_eq_some_iff.mp tail2
  obtain ⟨_, h4, tail4⟩ := Option.bind_eq_some_iff.mp tail3
  cases tail4
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_20, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (ct.optMany h0) (.cons rfl (.one (ct.optional h1)) (.cons rfl (ct.optMany h2) (.cons rfl (ct.optMany h3) (.cons rfl (.many (ct.many h4)) .nil)))))

theorem ordinary_interface_declaration {p0 : NodeId} {p1 : Option Items} {p2 : Option Items} {p3 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .InterfaceDeclaration p0 p1 p2 p3) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨19#usize, .Many p1⟩,
      ⟨67#usize, .Many p2⟩,
      ⟨8#usize, .Many (some p3)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_20]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_many_eq 19#usize p1
    | 3 => exact optional_many_eq 67#usize p2
    | 4 => simp only [many, Std.bind_ok]; rfl
    | _ + 5 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.mp tail2
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_20, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (ct.optMany h1) (.cons rfl (ct.optMany h2) (.cons rfl (.many (ct.many h3)) .nil)))))

theorem ordinary_heritage_clause {p0 : Bool} {p1 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .HeritageClause p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨68#usize, .Token (some (if p0 then .KwExtends else .KwImplements))⟩,
      ⟨69#usize, .Many (some p1)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_20]
    generalize k.val = j
    match j with
    | 0 => cases p0 <;> rfl
    | 1 => simp only [many, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp result
  cases p0
  all_goals
    refine direct_intro rows ?_ ?_
    · simp only [ordinary, layouts.ordinary, layouts.ordinary_20, form, context, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact (.cons rfl (.token _) (.cons rfl (.many (ct.many h1)) .nil))

theorem ordinary_heritage_base {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .HeritageBase p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨12#usize, .Many none⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_20]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [many, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_20, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl .absent .nil))

theorem ordinary_expression_with_type_arguments {p0 : NodeId} {p1 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ExpressionWithTypeArguments p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨12#usize, .Many (some p1)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_20]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [many, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_20, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.many (ct.many h1)) .nil))

end seedbed_typescript.parser.full.check_view
