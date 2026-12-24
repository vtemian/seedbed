import Proofs.TypeScript.Parser.FullCheckDispatch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem declaration_function (d : Decoded src x i raw v) {a : FunctionFields} {body : Option NodeId}
    (form : raw.kind = .FunctionDeclaration a body) : Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveFunctionDeclaration at read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rc
  obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨g, hg, finish⟩ := Option.bind_eq_some_iff.mp rf
  cases finish
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have star : Child src x (ghost i 3#usize a.star) (functionStar raw.context a.star) := by
    unfold functionStar
    apply synthetic_token d (by decide)
    intro s eq
    refine ⟨rfl, ?_⟩
    simp [part.virtual_header, form, eq, part.leaf, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  constructor
  · simp [part.direct_header, form, part.info, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.function.read, part.function.middle, borrowed_eq,
    handle_eq, virtual_child_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => simp [many]; exact .cell rfl .absent
  | 1 => simp [one]; exact .cell rfl (.one star)
  | 2 => simp [one]; exact .cell rfl (.one (ct.optional hb))
  | 3 => simp [many]; exact .cell rfl (ct.optMany hc)
  | 4 => simp [many]; exact .cell rfl (.many (ct.many he))
  | 5 => simp [one]; exact .cell rfl (.one (ct.optional hf))
  | 6 => simp [one]; exact .cell rfl (.one (ct.optional hg))
  | 7 => simp [many]; exact .cell rfl .absent
  | _ + 8 => exact (WP.spec_ok _).mpr .endOfSlots

def inner (c : Context) : Context := { c with decorator := false, allow_arrow_return := true }

theorem function_modifiers {a : FunctionFields} {body : NodeId} {pos : Usize}
    {modifier : Option text.Span} (d : Decoded src x i raw v)
    (form : raw.kind = .FunctionExpression pos modifier a body) :
    (do let f ← part.function.modifiers i pos modifier; ok (some f)) ⦃ r => Read src x r
      (some ⟨"modifiers", .many (functionModifiers (inner raw.context) pos modifier)⟩) ⦄ := by
  cases modifier with
  | none => simp [part.function.modifiers, many]; exact .cell rfl .absent
  | some s =>
    let m : Full.Node := .mk (specSpan s) .asyncKeyword .nil (fullFlags (inner raw.context))
    have attached : Rep src x (.Virtual i 2#usize) m := by
      have token : Child src x (ghost i 2#usize (some s))
          ((some s).map fun t => Full.Node.mk (specSpan t) .asyncKeyword .nil
            (fullFlags (inner raw.context))) := by
        apply synthetic_token d (by decide)
        intro t ht
        cases ht
        refine ⟨rfl, ?_⟩
        simp [part.virtual_header, form, part.leaf, check_view.context]
        exact ⟨rfl, rfl, rfl⟩
      cases token with
      | some related => exact related
    simp [part.function.modifiers, part.function.singleton]
    exact .cell rfl (.singleton (start := pos) (stop := s.stop) attached rfl)

theorem expression_function (d : Decoded src x i raw v) {a : FunctionFields}
    {modifier : Option text.Span} {pos : Usize} {body : NodeId}
    (form : raw.kind = .FunctionExpression pos modifier a body) : Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveFunctionExpression at read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rc
  obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨g, hg, finish⟩ := Option.bind_eq_some_iff.mp rf
  cases finish
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  have star : Child src x (ghost i 3#usize a.star) (functionStar (inner raw.context) a.star) := by
    unfold functionStar
    apply synthetic_token d (by decide)
    intro s eq
    refine ⟨rfl, ?_⟩
    simp [part.virtual_header, form, eq, part.leaf, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  constructor
  · simp [part.direct_header, form, part.info, check_view.context]
    exact ⟨rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.function.read, part.function.middle, borrowed_eq,
    handle_eq, virtual_child_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => exact function_modifiers d form
  | 1 => simp [one]; exact .cell rfl (.one star)
  | 2 => simp [one]; exact .cell rfl (.one (ct.optional hb))
  | 3 => simp [many]; exact .cell rfl (ct.optMany hc)
  | 4 => simp [many]; exact .cell rfl (.many (ct.many he))
  | 5 => simp [one]; exact .cell rfl (.one (ct.optional hf))
  | 6 => simp [one]; exact .cell rfl (.one (.some (.arena (ct hg))))
  | 7 => simp [part.derived]; exact .cell rfl (.derived .absent)
  | _ + 8 => exact (WP.spec_ok _).mpr .endOfSlots

end seedbed_typescript.parser.full.check_view
