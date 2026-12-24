import Proofs.TypeScript.Parser.FullCheckDirect
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript

open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem ordinary_js_doc_unknown_type
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsDocUnknownType) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_17, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_js_doc_namepath_type
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsDocNamepathType) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [⟨6#usize, .Derived⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_17]
    generalize k.val = j
    match j with
    | 0 => rfl
    | _ + 1 => rfl
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_17, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.derived .absent) .nil)

theorem ordinary_operator {p0 : token.TokenKind}
    (d : Decoded src x i raw v)
    (form : raw.kind = .Operator p0) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  obtain ⟨op, selected, rfl⟩ := Option.map_eq_some_iff.mp result
  have hk := ((Full.findToken_some Full.BinaryOp.distinct.1).mp selected).2
  rw [lowered hk] at form
  obtain ⟨tag, found, fits⟩ :
      ∃ tag, layouts.select_operator (token.TokenKind.ofNat op.token.ctorIdx) = ok (some tag) ∧
        tag.view = op.kind := by
    cases op <;> exact ⟨_, rfl, rfl⟩
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_17, form, found, context,
      Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, fits, rfl, rfl⟩
  · cases op <;> exact .nil

theorem ordinary_import_keyword
    (d : Decoded src x i raw v)
    (form : raw.kind = .ImportKeyword) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have rows : BySlot (direct raw i) [] := by
    intro k
    simp only [direct, layouts.direct, form, List.getElem?_nil]
  cases result
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_17, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact .nil

theorem ordinary_meta_property {p0 : token.TokenKind} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .MetaProperty p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨57#usize, .Token (some p0)⟩,
      ⟨4#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_17]
    generalize k.val = j
    match j with
    | 0 => rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp result
  unfold decodeMeta at tail1
  split at tail1
  case' isTrue eq =>
    have e : p0 = .KwNew := specTokenKind_injective eq
    subst p0
    cases tail1
  case' isFalse =>
    split at tail1
    case' isTrue eq =>
      have e : p0 = .KwImport := specTokenKind_injective eq
      subst p0
      cases tail1
    case isFalse => contradiction
  all_goals
    refine direct_intro rows ?_ ?_
    · simp only [ordinary, layouts.ordinary, layouts.ordinary_17, form, context, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact (.cons rfl (.token _) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_qualified_name {p0 : NodeId} {p1 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .QualifiedName p0 p1) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨72#usize, .One (some (.Arena p0))⟩,
      ⟨73#usize, .One (some (.Arena p1))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_17]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => simp only [one, Std.bind_ok]; rfl
    | _ + 2 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, rfl⟩ := Option.map_eq_some_iff.mp tail0
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_17, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (.one (.some (.arena (ct h1)))) .nil))

theorem ordinary_jsx_opening_element {p0 : NodeId} {p1 : Option Items} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxOpeningElement p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨95#usize, .One (some (.Arena p0))⟩,
      ⟨12#usize, .Many p1⟩,
      ⟨53#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_17]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => exact optional_many_eq 12#usize p1
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_17, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (ct.optMany h1) (.cons rfl (.one (.some (.arena (ct h2)))) .nil)))

theorem ordinary_jsx_self_closing_element {p0 : NodeId} {p1 : Option Items} {p2 : NodeId}
    (d : Decoded src x i raw v)
    (form : raw.kind = .JsxSelfClosingElement p0 p1 p2) : DirectResult src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have rows : BySlot (direct raw i) [⟨95#usize, .One (some (.Arena p0))⟩,
      ⟨12#usize, .Many p1⟩,
      ⟨53#usize, .One (some (.Arena p2))⟩] := by
    intro k
    simp only [direct, layouts.direct, form, layouts.direct_17]
    generalize k.val = j
    match j with
    | 0 => simp only [one, Std.bind_ok]; rfl
    | 1 => exact optional_many_eq 12#usize p1
    | 2 => simp only [one, Std.bind_ok]; rfl
    | _ + 3 => rfl
  obtain ⟨_, h0, tail0⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, h1, tail1⟩ := Option.bind_eq_some_iff.mp tail0
  obtain ⟨_, h2, rfl⟩ := Option.map_eq_some_iff.mp tail1
  refine direct_intro rows ?_ ?_
  · simp only [ordinary, layouts.ordinary, layouts.ordinary_17, form, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact (.cons rfl (.one (.some (.arena (ct h0)))) (.cons rfl (ct.optMany h1) (.cons rfl (.one (.some (.arena (ct h2)))) .nil)))

end seedbed_typescript.parser.full.check_view
