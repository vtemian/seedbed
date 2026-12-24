import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_async_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .AsyncKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_3, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_keyword_type {p0 : token.TokenKind}
    (d : Decoded src x i raw v)
    (form : raw.kind = .KeywordType p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases hs : Full.primitiveSelect (specTokenKind p0)
  case none => rw [hs] at result; contradiction
  case' some entry =>
    rw [hs] at result
    obtain ⟨hm, hk⟩ := Full.primitiveSelect_some.mp hs
    rw [lowered hk] at form
    simp only [Full.primitiveKeywords, Full.dottedKeywords, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases result
  all_goals
    refine direct_intro rows ?_ ?_
    · simp only [ordinary, layouts.ordinary, layouts.ordinary_3, form, layouts.select_keyword_type]
      erw [Std.bind_ok]
      simp only [context, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact .nil

theorem ordinary_type_operator {p0 : TypeOperator} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .TypeOperator p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨88#usize, .Token (some (match p0 with | .Keyof => .KwKeyof | .Unique => .KwUnique | .Readonly => .KwReadonly))⟩,
      ⟨6#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_3]
    generalize k.val = j
    match j with
    | 0 => cases p0 <;> rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp result
  cases p0
  all_goals
    refine direct_intro rows ?_ ?_
    · simp only [ordinary, layouts.ordinary, layouts.ordinary_3, form, context, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact (.cons rfl (.token _) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_modifier {p0 : token.TokenKind}
    (d : Decoded src x i raw v)
    (form : raw.kind = .Modifier p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases hs : Full.modifierSelect (specTokenKind p0)
  case none => rw [hs] at result; contradiction
  case' some entry =>
    rw [hs] at result
    obtain ⟨hm, hk⟩ := Full.modifierSelect_some.mp hs
    rw [lowered hk] at form
    simp only [Full.modifierKeywords, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases result
  all_goals
    refine direct_intro rows ?_ ?_
    · simp only [ordinary, layouts.ordinary, layouts.ordinary_3, form, layouts.select_modifier]
      erw [Std.bind_ok]
      simp only [context, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact .nil

theorem ordinary_super_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .SuperKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_3, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_null_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .NullKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_3, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_true_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .TrueKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_3, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_false_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .FalseKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_3, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

end seedbed_typescript.parser.full.check_view
