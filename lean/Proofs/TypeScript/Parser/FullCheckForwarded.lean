import Proofs.TypeScript.Parser.FullCheckDecorated
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}
variable {mods : Items} {base : NodeId}

theorem modified_fields {ms : Initial.Items Full.Node} {n : Full.Node}
    {fs : Full.Fields Full.Node Full.Kind.parameter.layout}
    (added : addModifiers ms n = some fs) :
    slots fs = ⟨"modifiers", .many (some ms)⟩ :: (fields n).tail := by
  obtain ⟨_, k, old, _⟩ := n
  cases k <;> try contradiction
  cases old
  cases added
  rfl

theorem modified_parameter (d : Decoded src x i raw v)
    (kind : raw.kind = .ModifiedParameter mods base) (ih : Earlier src x i) :
    Ready src x i v := by
  have result := d.result
  simp only [decodeNode, d.bounds, kind, ↓reduceIte] at result
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp result
  constructor
  · intro span deny
    rw [part.underlying, part.underlying_loop]
    step with Parser.node_spec x.parser i as ⟨found, hf⟩
    rw [hf, d.look]
    cases deny <;> simp only [kind, part.direct_header, part.info, context, Std.bind_ok] <;>
      exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  unfold resolveModifiedParameter at read
  obtain ⟨ms, hm, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨prev, hp, added⟩ := Option.bind_eq_some_iff.mp rest
  have earlier := resolve_child (parent := i) (a := x.parser) hp
  intro k
  rw [arena_unroll d k]
  have changeFields : fields (.mk (specSpan raw.span) .parameter fs (fullFlags raw.context)) =
      ⟨"modifiers", .many (some ms)⟩ :: (fields prev).tail := modified_fields added
  rw [changeFields]
  by_cases zero : k = 0#usize
  · subst k
    simp only [kind, ownerBase, ownedField, ↓reduceIte]
    exact (WP.spec_ok _).mpr (.cell rfl (.many ((prior x src i).many hm)))
  · have smaller := earlier.1
    simp only [kind, ownerBase, ite_eq_right zero, ite_eq_right (show ¬base ≥ i by scalar_tac)]
    have hk : k.val ≠ 0 := by scalar_tac
    have same : (⟨"modifiers", .many (some ms)⟩ :: (fields prev).tail)[k.val]? =
        (fields prev)[k.val]? := by
      cases hk' : k.val with
      | zero => contradiction
      | succ j => cases fields prev <;> simp
    rw [same]
    exact (ih earlier.1 earlier.2).rows k

private theorem type_of_fields {prev : Full.Node}
    {fs : Full.Fields Full.Node Full.Kind.importType.layout} (yes : importOfFields prev = some fs) :
    (slots fs)[4]? = some ⟨"isTypeOf", .flag true⟩ ∧
    ∀ j, j ≠ 4 → (slots fs)[j]? = (fields prev)[j]? := by
  obtain ⟨_, k, old, _⟩ := prev
  cases k <;> try contradiction
  cases old with | child _ tail =>
    cases tail with | optional _ tail =>
      cases tail with | optional _ tail =>
        cases tail with | optionalMany _ tail =>
          cases tail with | flag _ tail =>
            cases tail
            cases yes
            refine ⟨rfl, ?_⟩
            intro j ne
            match j with
            | 0 | 1 | 2 | 3 | _ + 5 => rfl
            | 4 => contradiction

theorem type_of_import (d : Decoded src x i raw v)
    (kind : raw.kind = .TypeOfImport base) (ih : Earlier src x i) :
    Ready src x i v := by
  have result := d.result
  simp only [decodeNode, d.bounds, kind, ↓reduceIte] at result
  obtain ⟨prev, hp, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨fs, ok, rfl⟩ := Option.map_eq_some_iff.mp rest
  constructor
  · intro span deny
    rw [part.underlying, part.underlying_loop]
    step with Parser.node_spec x.parser i as ⟨found, hf⟩
    rw [hf, d.look]
    cases deny <;> simp only [kind, part.direct_header, part.info, context, Std.bind_ok] <;>
      exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  have earlier := resolve_child (parent := i) (a := x.parser) hp
  intro k
  rw [arena_unroll d k]
  by_cases fourth : k = 4#usize
  · subst k
    simp only [kind, ownerBase, ownedField, ↓reduceIte, fields]
    rw [show (4#usize).val = 4 by rfl, (type_of_fields ok).1]
    exact (WP.spec_ok _).mpr (.cell rfl (.flag true))
  · have smaller := earlier.1
    simp only [kind, ownerBase, fields, ite_eq_right fourth,
      ite_eq_right (show ¬base ≥ i by scalar_tac)]
    rw [(type_of_fields ok).2 k.val (by scalar_tac)]
    exact (ih earlier.1 earlier.2).rows k

theorem loop_rows (d : Decoded src x i raw v)
    (kind : raw.kind = .LoopDeclarations base) (ih : Earlier src x i) :
    Ready src x i v := by
  have result := d.result
  simp only [decodeNode, d.bounds, kind, ↓reduceIte] at result
  obtain ⟨prev, hp, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, ok, rfl⟩ := Option.map_eq_some_iff.mp rest
  have earlier := resolve_child (parent := i) (a := x.parser) hp
  have smaller := earlier.1
  have next := ih earlier.1 earlier.2
  obtain ⟨s, tag, fs, flags⟩ := prev
  cases tag <;> try contradiction
  cases ok
  constructor
  · intro span deny
    rw [part.underlying, part.underlying_loop]
    step with Parser.node_spec x.parser i as ⟨found, hf⟩
    rw [hf, d.look]
    cases deny with
    | none =>
      simp only [kind, core.option.Option.is_none, Std.bind_ok, ↓reduceIte,
        ite_eq_right (show ¬base ≥ i by scalar_tac)]
      exact next.head span (some (!raw.context.allow_in))
    | some b =>
      simp only [kind, core.option.Option.is_none, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
        ite_eq_right (show ¬base ≥ i by scalar_tac)]
      exact next.head span (some b)
  · intro k
    rw [arena_unroll d k]
    simp only [kind, ownerBase, ite_eq_right (show ¬base ≥ i by scalar_tac)]
    exact next.rows k

end seedbed_typescript.parser.full.check_view
