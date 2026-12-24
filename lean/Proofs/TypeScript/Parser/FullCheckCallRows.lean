import Proofs.TypeScript.Parser.FullCheckCallTarget
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem call_fields (d : Decoded src x i raw v) {id : NodeId} {args : Items}
    (form : raw.kind = .CallExpression id args) : Inline src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp rest
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  constructor
  · simp only [part.direct_header, form, part.info, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.call.read]
  apply WP.spec_bind (target_none (ct hn))
  rintro ⟨expr, ts⟩ ⟨child, types⟩
  generalize k.val = j
  match j with
  | 0 =>
    simp only [one, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl (.one (.some (.arena child))))
  | 1 =>
    simp only [one, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl (.one .none))
  | 2 =>
    simp only [many, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl types)
  | 3 =>
    simp only [many, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl (.many (ct.many hx)))
  | _ + 4 => exact (WP.spec_ok _).mpr .endOfSlots

theorem tagged_fields (d : Decoded src x i raw v) {id tpl : NodeId}
    (form : raw.kind = .TaggedTemplateExpression id tpl) : Inline src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp rest
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  constructor
  · simp only [part.direct_header, form, part.info, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.call.read]
  apply WP.spec_bind (target_none (ct hn))
  rintro ⟨expr, ts⟩ ⟨child, types⟩
  generalize k.val = j
  match j with
  | 0 =>
    simp only [one, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl (.one (.some (.arena child))))
  | 1 =>
    simp only [one, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl (.one .none))
  | 2 =>
    simp only [many, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl types)
  | 3 =>
    simp only [one, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl (.one (.some (.arena (ct ht)))))
  | _ + 4 => exact (WP.spec_ok _).mpr .endOfSlots

theorem new_fields (d : Decoded src x i raw v) {id : NodeId} {args : Option Items}
    (form : raw.kind = .NewExpression id args) : Inline src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  obtain ⟨n, hn, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp rest
  have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
  constructor
  · simp only [part.direct_header, form, part.info, context, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  intro k
  simp only [part.inline_field, form, part.call.read, borrowed_eq, Std.bind_ok]
  apply WP.spec_bind (target_none (ct hn))
  rintro ⟨expr, ts⟩ ⟨child, types⟩
  generalize k.val = j
  match j with
  | 0 =>
    simp only [one, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl (.one (.some (.arena child))))
  | 1 =>
    simp only [many, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl types)
  | 2 =>
    simp only [many, Std.bind_ok]
    erw [WP.spec_ok]
    exact (.cell rfl (ct.optMany hx))
  | _ + 3 => exact (WP.spec_ok _).mpr .endOfSlots

end seedbed_typescript.parser.full.check_view
