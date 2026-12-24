import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_equals_greater_than_token
    (d : Decoded src x i raw v)
    (form : raw.kind = .EqualsGreaterThanToken) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_11, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_index_signature {p0 : Items} {p1 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .IndexSignature p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨20#usize, .Many (some p0)⟩,
      ⟨6#usize, .One (maybe p1)⟩,
      ⟨12#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_11]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [many, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 6#usize p1
    | 3 => rfl
    | _ + 4 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  cases tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_11, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.many (ct.many h0)) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.derived .absent) .nil))))

theorem ordinary_call_signature {p0 : Option Items} {p1 : Items} {p2 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .CallSignature p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨19#usize, .Many p0⟩,
      ⟨20#usize, .Many (some p1)⟩,
      ⟨6#usize, .One (maybe p2)⟩,
      ⟨12#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_11]
    generalize k.val = j
    match j with
    | 0 => exact optional_many_eq 19#usize p0
    | 1 => simp only [many, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 6#usize p2
    | 3 => rfl
    | _ + 4 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  cases tail2
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_11, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (ct.optMany h0) (.cons rfl (.many (ct.many h1)) (.cons rfl (.one (ct.optional h2)) (.cons rfl (.derived .absent) .nil))))

theorem ordinary_construct_signature {p0 : Option Items} {p1 : Items} {p2 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ConstructSignature p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨19#usize, .Many p0⟩,
      ⟨20#usize, .Many (some p1)⟩,
      ⟨6#usize, .One (maybe p2)⟩,
      ⟨12#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_11]
    generalize k.val = j
    match j with
    | 0 => exact optional_many_eq 19#usize p0
    | 1 => simp only [many, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 6#usize p2
    | 3 => rfl
    | _ + 4 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  cases tail2
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_11, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (ct.optMany h0) (.cons rfl (.many (ct.many h1)) (.cons rfl (.one (ct.optional h2)) (.cons rfl (.derived .absent) .nil))))

theorem ordinary_get_accessor {p0 : NodeId} {p1 : Option Items} {p2 : Items} {p3 : Option NodeId} {p4 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .GetAccessor p0 p1 p2 p3 p4) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨19#usize, .Many p1⟩,
      ⟨20#usize, .Many (some p2)⟩,
      ⟨6#usize, .One (maybe p3)⟩,
      ⟨21#usize, .One (maybe p4)⟩,
      ⟨12#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_11]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_many_eq 19#usize p1
    | 3 => simp only [many, Std.bind_ok]; rfl
    | 4 => exact optional_one_eq 6#usize p3
    | 5 => exact optional_one_eq 21#usize p4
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
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_11, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (ct.optMany h1) (.cons rfl (.many (ct.many h2)) (.cons rfl (.one (ct.optional h3)) (.cons rfl (.one (ct.optional h4)) (.cons rfl (.derived .absent) .nil)))))))

theorem ordinary_set_accessor {p0 : NodeId} {p1 : Option Items} {p2 : Items} {p3 : Option NodeId} {p4 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .SetAccessor p0 p1 p2 p3 p4) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨19#usize, .Many p1⟩,
      ⟨20#usize, .Many (some p2)⟩,
      ⟨6#usize, .One (maybe p3)⟩,
      ⟨21#usize, .One (maybe p4)⟩,
      ⟨12#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_11]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_many_eq 19#usize p1
    | 3 => simp only [many, Std.bind_ok]; rfl
    | 4 => exact optional_one_eq 6#usize p3
    | 5 => exact optional_one_eq 21#usize p4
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
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_11, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (ct.optMany h1) (.cons rfl (.many (ct.many h2)) (.cons rfl (.one (ct.optional h3)) (.cons rfl (.one (ct.optional h4)) (.cons rfl (.derived .absent) .nil)))))))

theorem ordinary_type_alias_declaration {p0 : NodeId} {p1 : Option Items} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .TypeAliasDeclaration p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨4#usize, .One (some (.Arena p0))⟩,
      ⟨19#usize, .Many p1⟩,
      ⟨6#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_11]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_many_eq 19#usize p1
    | 3 => simp only [one, Std.bind_ok]; rfl
    | _ + 4 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_11, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (ct.optMany h1) (.cons rfl (.one (.some (.arena (ct h2)))) .nil))))

end seedbed_typescript.parser.full.check_view
