import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_if_statement {p0 : NodeId} {p1 : NodeId} {p2 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .IfStatement p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨32#usize, .One (some (.Arena p1))⟩,
      ⟨33#usize, .One (maybe p2)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_8]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => exact optional_one_eq 33#usize p2
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_8, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one (ct.optional h2)) .nil)))

theorem ordinary_with_statement {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .WithStatement p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨28#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_8]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_8, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_labeled_statement {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .LabeledStatement p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨34#usize, .One (some (.Arena p0))⟩,
      ⟨28#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_8]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_8, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_while_statement {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .WhileStatement p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨28#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_8]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_8, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_do_statement {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .DoStatement p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨28#usize, .One (some (.Arena p0))⟩,
      ⟨10#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_8]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_8, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_for_statement {p0 : Option NodeId} {p1 : Option NodeId} {p2 : Option NodeId} {p3 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ForStatement p0 p1 p2 p3) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨7#usize, .One (maybe p0)⟩,
      ⟨35#usize, .One (maybe p1)⟩,
      ⟨36#usize, .One (maybe p2)⟩,
      ⟨28#usize, .One (some (.Arena p3))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_8]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 7#usize p0
    | 1 => exact optional_one_eq 35#usize p1
    | 2 => exact optional_one_eq 36#usize p2
    | 3 => simp only [one, Std.bind_ok]; rfl
    | _ + 4 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.mp tail2
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_8, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (ct.optional h2)) (.cons rfl (.one (.some (.arena (ct h3)))) .nil))))

theorem ordinary_for_in_statement {p0 : NodeId} {p1 : NodeId} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ForInStatement p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨7#usize, .One (some (.Arena p0))⟩,
      ⟨10#usize, .One (some (.Arena p1))⟩,
      ⟨28#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_8]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_8, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one (.some (.arena (ct h2)))) .nil)))

end seedbed_typescript.parser.full.check_view
