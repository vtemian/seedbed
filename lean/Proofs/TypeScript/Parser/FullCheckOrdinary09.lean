import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_switch_statement {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .SwitchStatement p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨37#usize, .One (some (.Arena p1))⟩,
      ⟨38#usize, .Flag false⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_9]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_9, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.flag _) .nil)))

theorem ordinary_case_block {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .CaseBlock p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨39#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_9]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_9, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_case_clause {p0 : NodeId} {p1 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .CaseClause p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨0#usize, .Many (some p1)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_9]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [many, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_9, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.many (ct.many h1)) .nil))

theorem ordinary_default_clause {p0 : Items}
    (d : Decoded src x i raw v)
    (form : raw.kind = .DefaultClause p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨0#usize, .Many (some p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_9]
    generalize k.val = j
    match j with
    | 0 => simp only [many, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_9, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.many (ct.many h0)) .nil)

theorem ordinary_try_statement {p0 : NodeId} {p1 : Option NodeId} {p2 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .TryStatement p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨40#usize, .One (some (.Arena p0))⟩,
      ⟨41#usize, .One (maybe p1)⟩,
      ⟨42#usize, .One (maybe p2)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_9]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => exact optional_one_eq 41#usize p1
    | 2 => exact optional_one_eq 42#usize p2
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_9, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (ct.optional h1)) (.cons rfl (.one (ct.optional h2)) .nil)))

theorem ordinary_catch_clause {p0 : Option NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .CatchClause p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨43#usize, .One (maybe p0)⟩,
      ⟨44#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_9]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 43#usize p0
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_9, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_break_statement {p0 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .BreakStatement p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨34#usize, .One (maybe p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_9]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 34#usize p0
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_9, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) .nil)

theorem ordinary_continue_statement {p0 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ContinueStatement p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨34#usize, .One (maybe p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_9]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 34#usize p0
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_9, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) .nil)

end seedbed_typescript.parser.full.check_view
