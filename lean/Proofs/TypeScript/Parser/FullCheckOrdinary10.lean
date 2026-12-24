import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_debugger_statement
    (d : Decoded src x i raw v)
    (form : raw.kind = .DebuggerStatement) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_10, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_yield_expression {p0 : Option NodeId} {p1 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .YieldExpression p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨23#usize, .One (maybe p0)⟩,
      ⟨10#usize, .One (maybe p1)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_10]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 23#usize p0
    | 1 => exact optional_one_eq 10#usize p1
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_10, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) (.cons rfl (.one (ct.optional h1)) .nil))

theorem ordinary_binary_expression {p0 : NodeId} {p1 : NodeId} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .BinaryExpression p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨72#usize, .One (some (.Arena p0))⟩,
      ⟨101#usize, .One (some (.Arena p1))⟩,
      ⟨73#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_10]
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
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_10, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one (.some (.arena (ct h2)))) .nil)))

theorem ordinary_as_expression {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .AsExpression p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨6#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_10]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_10, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_satisfies_expression {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .SatisfiesExpression p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩,
      ⟨6#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_10]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_10, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_conditional_expression {p0 : NodeId} {p1 : NodeId} {p2 : NodeId} {p3 : NodeId} {p4 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ConditionalExpression p0 p1 p2 p3 p4) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨35#usize, .One (some (.Arena p0))⟩,
      ⟨5#usize, .One (some (.Arena p1))⟩,
      ⟨102#usize, .One (some (.Arena p2))⟩,
      ⟨103#usize, .One (some (.Arena p3))⟩,
      ⟨104#usize, .One (some (.Arena p4))⟩,
      ⟨105#usize, .Derived⟩,
      ⟨106#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_10]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | 3 => simp only [one, Std.bind_ok]; rfl
    | 4 => simp only [one, Std.bind_ok]; rfl
    | 5 => rfl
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
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_10, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one (.some (.arena (ct h2)))) (.cons rfl (.one (.some (.arena (ct h3)))) (.cons rfl (.one (.some (.arena (ct h4)))) (.cons rfl (.derived .absent) (.cons rfl (.derived .absent) .nil)))))))

theorem ordinary_conditional_type {p0 : NodeId} {p1 : NodeId} {p2 : NodeId} {p3 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ConditionalType p0 p1 p2 p3) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨78#usize, .One (some (.Arena p0))⟩,
      ⟨79#usize, .One (some (.Arena p1))⟩,
      ⟨80#usize, .One (some (.Arena p2))⟩,
      ⟨81#usize, .One (some (.Arena p3))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_10]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | 2 => simp only [one, Std.bind_ok]; rfl
    | 3 => simp only [one, Std.bind_ok]; rfl
    | _ + 4 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, tail2⟩ := Option.bind_eq_some_iff.mp tail1
  obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.mp tail2
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_10, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) (.cons rfl (.one (.some (.arena (ct h2)))) (.cons rfl (.one (.some (.arena (ct h3)))) .nil))))

end seedbed_typescript.parser.full.check_view
