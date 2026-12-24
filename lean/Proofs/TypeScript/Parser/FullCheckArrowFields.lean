import Proofs.TypeScript.Parser.FullCheckDispatch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem singleton_slot {a : Option NodeId} {ns : Option Full.Node}
    (role : Usize) (key : String) (start : Usize) (hr : RoleRel role key)
    (value : Child src x (maybe a) ns) :
    part.function.arrow_list x.parser role start a ⦃ r =>
      Read src x r (some ⟨key, .many (ns.map (Full.arrowSingleton start.val))⟩) ⦄ := by
  cases a with
  | none =>
    cases value
    exact (WP.spec_ok _).mpr (.cell hr .absent)
  | some id =>
    cases value with
    | some rep =>
      cases rep with
      | arena good =>
        obtain ⟨n, look, hd⟩ := good.lookup
        unfold part.function.arrow_list
        step with Parser.node_spec x.parser id as ⟨found, hf⟩
        rw [hf, look]
        exact (WP.spec_ok _).mpr (.cell hr (.singleton (.arena good)
          (congrArg (·.stop) (decodeNode_span hd))))

theorem simple_arrow (d : Decoded src x i raw v) {pos start : Usize}
    {modifier : Option NodeId} {param marker body : NodeId}
    (form : raw.kind = .SimpleArrow pos modifier start param marker body) :
    Inline src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, ↓reduceIte] at result
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp result
  unfold resolveSimpleArrow at read
  obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, finish⟩ := Option.bind_eq_some_iff.mp rc
  cases finish
  have ct := prior x src i
  constructor
  · simp only [part.direct_header, form]
    exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.function.read]
  generalize k.val = j
  match j with
  | 0 => exact singleton_slot 2#usize "modifiers" pos rfl (ct.optional ha)
  | 1 => exact (WP.spec_ok _).mpr (.cell rfl .absent)
  | 2 => exact singleton_slot (a := some param) 20#usize "parameters" start rfl (.some (.arena (ct hb)))
  | 3 => exact (WP.spec_ok _).mpr (.cell rfl (.one .none))
  | 4 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some (.arena (ct hc)))))
  | 5 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some (.arena (ct he)))))
  | 6 => exact (WP.spec_ok _).mpr (.cell rfl (.derived .absent))
  | _ + 7 => exact (WP.spec_ok _).mpr .endOfSlots

theorem paren_arrow (d : Decoded src x i raw v) {pos : Usize}
    {modifier result : Option NodeId} {types : Option Items} {params : Items} {marker body : NodeId}
    (form : raw.kind = .ParenArrow pos modifier types params result marker body) :
    Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveParenArrow at read
  obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, re⟩ := Option.bind_eq_some_iff.mp rc
  obtain ⟨f, hf, rf⟩ := Option.bind_eq_some_iff.mp re
  obtain ⟨g, hg, finish⟩ := Option.bind_eq_some_iff.mp rf
  cases finish
  have ct := prior x src i
  constructor
  · simp only [part.direct_header, form]
    exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.function.read, borrowed_eq, handle_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => exact singleton_slot 2#usize "modifiers" pos rfl (ct.optional ha)
  | 1 => exact (WP.spec_ok _).mpr (.cell rfl (ct.optMany hb))
  | 2 => exact (WP.spec_ok _).mpr (.cell rfl (.many (ct.many hc)))
  | 3 => exact (WP.spec_ok _).mpr (.cell rfl (.one (ct.optional he)))
  | 4 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some (.arena (ct hf)))))
  | 5 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some (.arena (ct hg)))))
  | 6 => exact (WP.spec_ok _).mpr (.cell rfl (.derived .absent))
  | _ + 7 => exact (WP.spec_ok _).mpr .endOfSlots

theorem constructor_type (d : Decoded src x i raw v) {pos : Usize}
    {modifier : Option NodeId} {types : Option Items} {params : Items} {result : NodeId}
    (form : raw.kind = .ConstructorType pos modifier types params result) :
    Inline src x i raw v := by
  have hit := d.result
  simp only [decodeNode, d.bounds, form, ↓reduceIte] at hit
  obtain ⟨fs, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  unfold resolveConstructorType at read
  obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
  obtain ⟨c, hc, rc⟩ := Option.bind_eq_some_iff.mp rb
  obtain ⟨e, he, finish⟩ := Option.bind_eq_some_iff.mp rc
  cases finish
  have ct := prior x src i
  constructor
  · simp only [part.direct_header, form]
    exact (WP.spec_ok _).mpr ⟨_, rfl, rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.function.read, borrowed_eq, Std.bind_ok]
  generalize k.val = j
  match j with
  | 0 => exact singleton_slot 2#usize "modifiers" pos rfl (ct.optional ha)
  | 1 => exact (WP.spec_ok _).mpr (.cell rfl (ct.optMany hb))
  | 2 => exact (WP.spec_ok _).mpr (.cell rfl (.many (ct.many hc)))
  | 3 => exact (WP.spec_ok _).mpr (.cell rfl (.one (.some (.arena (ct he)))))
  | 4 => exact (WP.spec_ok _).mpr (.cell rfl (.derived .absent))
  | _ + 5 => exact (WP.spec_ok _).mpr .endOfSlots

end seedbed_typescript.parser.full.check_view
