import Proofs.TypeScript.Parser.FullCheckDispatch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem this_parameter (d : Decoded src x i raw v) {stop : Usize} {ty : Option NodeId}
    (form : raw.kind = .ThisParameter stop ty) : Inline src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form] at result
  obtain ⟨ann, ok, rfl⟩ := Option.map_eq_some_iff.mp result
  have ident : Rep src x (.Virtual i 0#usize) (nameNode raw stop) := by
    refine synthetic_name d ?_ rfl
    simp only [part.virtual_header, form, context, Std.bind_ok]
    exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  constructor
  · simp only [part.direct_header, form, part.info, context, Std.bind_ok]
    exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form]
  exact parameter_spec ident (CoversIds.optional (prior x src i) ok) k

theorem virtual_reference (d : Decoded src x i raw v)
    (form : raw.kind = .MissingTypeReference ∨ raw.kind = .JsDocFunctionReference) :
    Inline src x i raw v := by
  have result := d.result
  rcases form with eq | eq
  all_goals
    simp only [decodeNode, d.bounds, eq] at result
    cases result
    have ident : Rep src x (.Virtual i 0#usize)
        (.mk (specSpan raw.span) .identifier (.derived .nil) (fullFlags raw.context)) := by
      refine synthetic_name d ?_ rfl
      simp only [part.virtual_header, eq, part.info, context, Std.bind_ok]
      exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
    constructor
    · simp only [part.direct_header, eq, part.info, context, Std.bind_ok]
      exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
    intro k
    simp only [part.inline_field, eq, one, many, Std.bind_ok]
    generalize k.val = j
    match j with
    | 0 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some ident)))
    | 1 => exact (WP.spec_ok _).mpr (.cell rfl .absent)
    | _ + 2 => exact (WP.spec_ok _).mpr .endOfSlots

theorem loop_await (d : Decoded src x i raw v) {aw : Option text.Span} {init expr body : NodeId}
    (form : raw.kind = .ForOfStatement aw init expr body) : Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form] at hit
  obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp rb
  have ct := @prior x src i
  have keyword : Child src x (ghost i 7#usize aw) (loopAwait (fullFlags raw.context) aw) := by
    unfold loopAwait
    apply synthetic_token d (by decide)
    intro s eq
    refine ⟨rfl, ?_⟩
    simp only [part.virtual_header, form, eq, part.leaf, context, Std.bind_ok,
      Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  constructor
  · simp only [part.direct_header, form, part.info, context, Std.bind_ok]
    exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, virtual_child_eq, one, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => exact (WP.spec_ok _).mpr (.cell rfl (.one keyword))
  | 1 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some (.arena (ct ha)))))
  | 2 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some (.arena (ct hb)))))
  | 3 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some (.arena (ct hc)))))
  | _ + 4 => exact (WP.spec_ok _).mpr .endOfSlots

end seedbed_typescript.parser.full.check_view
