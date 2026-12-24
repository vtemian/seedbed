import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_numeric_literal
    (d : Decoded src x i raw v)
    (form : raw.kind = .NumericLiteral) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [⟨58#usize, .Derived⟩,
      ⟨59#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_7]
    generalize k.val = j
    match j with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_7, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.derived .number) (.cons rfl (.derived .numericFlags) .nil))

theorem ordinary_big_int_literal
    (d : Decoded src x i raw v)
    (form : raw.kind = .BigIntLiteral) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [⟨58#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_7]
    generalize k.val = j
    match j with
    | 0 => rfl
    | _ + 1 => rfl
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_7, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.derived .bigint) .nil)

theorem ordinary_string_literal {p0 : Bool}
    (d : Decoded src x i raw v)
    (form : raw.kind = .StringLiteral p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [⟨58#usize, .Derived⟩,
      ⟨60#usize, .Derived⟩,
      ⟨61#usize, .Flag p0⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_7]
    generalize k.val = j
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_7, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.derived .string) (.cons rfl (.derived .absent) (.cons rfl (.flag _) .nil)))

theorem ordinary_regular_expression_literal
    (d : Decoded src x i raw v)
    (form : raw.kind = .RegularExpressionLiteral) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [⟨58#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_7]
    generalize k.val = j
    match j with
    | 0 => rfl
    | _ + 1 => rfl
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_7, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.derived .spelling) .nil)

theorem ordinary_empty_statement
    (d : Decoded src x i raw v)
    (form : raw.kind = .EmptyStatement) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_7, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_return_statement {p0 : Option NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ReturnStatement p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (maybe p0)⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_7]
    generalize k.val = j
    match j with
    | 0 => exact optional_one_eq 10#usize p0
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_7, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (ct.optional h0)) .nil)

theorem ordinary_throw_statement {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ThrowStatement p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_7]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_7, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

theorem ordinary_expression_statement {p0 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .ExpressionStatement p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨10#usize, .One (some (.Arena p0))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_7]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | _ + 1 => rfl
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.mp result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_7, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) .nil)

end seedbed_typescript.parser.full.check_view
