import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_parameter {p0 : Option Items} {p1 : Option NodeId} {p2 : NodeId} {p3 : Option NodeId} {p4 : Option NodeId} {p5 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .Parameter p0 p1 p2 p3 p4 p5) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many p0⟩,
      ⟨3#usize, .One (maybe p1)⟩,
      ⟨4#usize, .One (some (.Arena p2))⟩,
      ⟨5#usize, .One (maybe p3)⟩,
      ⟨6#usize, .One (maybe p4)⟩,
      ⟨7#usize, .One (maybe p5)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_23]
    generalize k.val = j
    match j with
    | 0 => exact optional_many_eq 2#usize p0
    | 1 => exact optional_one_eq 3#usize p1
    | 2 => simp only [one, Std.bind_ok]; rfl
    | 3 => exact optional_one_eq 5#usize p3
    | 4 => exact optional_one_eq 6#usize p4
    | 5 => exact optional_one_eq 7#usize p5
    | _ + 6 => rfl
  obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, tail3⟩ := Option.bind_eq_some_iff.mp tail2
  obtain ⟨_, h4, tail4⟩ := Option.bind_eq_some_iff.mp tail3
  obtain ⟨_, h5, tail5⟩ := Option.bind_eq_some_iff.mp tail4
  cases tail5
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_23, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (ct.optMany h0) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (.some (.arena (ct h2)))) (.cons rfl (.one (ct.optional h3)) (.cons rfl (.one (ct.optional h4)) (.cons rfl (.one (ct.optional h5)) .nil))))))

theorem ordinary_class_static_block_declaration {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ClassStaticBlockDeclaration p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨2#usize, .Many none⟩,
      ⟨21#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_23]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_23, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl .absent (.cons rfl (.one (.some (.arena (ct h0)))) .nil))

end seedbed_typescript.parser.full.check_view
