import Proofs.TypeScript.Parser.FullCheckCallTarget
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

theorem optional_fields (d : Decoded src x i raw v) {id : NodeId} {q : Option NodeId}
    {action : Access} (form : raw.kind = .Optional id q action) : Inline src x i raw v := by
  have result := d.result
  simp only [decodeNode, d.bounds, form, and_self, ↓reduceIte] at result
  obtain ⟨n, hn, cont⟩ := Option.bind_eq_some_iff.mp result
  split at cont
  next same =>
    obtain ⟨mark, hm, rest⟩ := Option.bind_eq_some_iff.mp cont
    obtain ⟨a, read, rfl⟩ := Option.map_eq_some_iff.mp rest
    have ct : CoversIds src x (decode src (x.parser.nodes.val.take i.val)) := prior x src i
    have head := ct hn
    have question := ct.optional hm
    cases action with
    | Call types args =>
      obtain ⟨ts, xs, ht, hx, build⟩ := call_rows read
      rw [build, same]
      constructor
      · simp only [part.direct_header, form, part.call.header, part.info, context, Std.bind_ok, WP.spec_ok]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      intro k
      simp only [part.inline_field, form, part.call.read, part.call.action, borrowed_eq,
        handle_eq, Std.bind_ok]
      apply WP.spec_bind (target_spec head question (ct.optMany ht))
      rintro ⟨expr, out⟩ ⟨child, actual⟩
      generalize k.val = j
      match j with
      | 0 =>
        simp only [one, Std.bind_ok]
        erw [WP.spec_ok]
        exact (.cell rfl (.one (.some (.arena child))))
      | 1 =>
        simp only [one, Std.bind_ok]
        erw [WP.spec_ok]
        exact (.cell rfl (.one question))
      | 2 =>
        simp only [many, Std.bind_ok]
        erw [WP.spec_ok]
        exact (.cell rfl actual)
      | 3 =>
        simp only [many, Std.bind_ok]
        erw [WP.spec_ok]
        exact (.cell rfl (.many (ct.many hx)))
      | _ + 4 => exact (WP.spec_ok _).mpr .endOfSlots
    | Tagged types tpl =>
      obtain ⟨ts, t, ht, hv, build⟩ := tagged_rows read
      rw [build, same]
      constructor
      · simp only [part.direct_header, form, part.call.header, part.info, context, Std.bind_ok, WP.spec_ok]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      intro k
      simp only [part.inline_field, form, part.call.read, part.call.action, borrowed_eq,
        handle_eq, Std.bind_ok]
      apply WP.spec_bind (target_spec head question (ct.optMany ht))
      rintro ⟨expr, out⟩ ⟨child, actual⟩
      generalize k.val = j
      match j with
      | 0 =>
        simp only [one, Std.bind_ok]
        erw [WP.spec_ok]
        exact (.cell rfl (.one (.some (.arena child))))
      | 1 =>
        simp only [one, Std.bind_ok]
        erw [WP.spec_ok]
        exact (.cell rfl (.one question))
      | 2 =>
        simp only [many, Std.bind_ok]
        erw [WP.spec_ok]
        exact (.cell rfl actual)
      | 3 =>
        simp only [one, Std.bind_ok]
        erw [WP.spec_ok]
        exact (.cell rfl (.one (.some (.arena (ct hv)))))
      | _ + 4 => exact (WP.spec_ok _).mpr .endOfSlots
    | Property key | Element key =>
      obtain ⟨keyNode, hk, rfl⟩ := Option.map_eq_some_iff.mp read
      simp only [Full.Suffix.build, same]
      constructor
      · simp only [part.direct_header, form, part.call.header, part.info, context, Std.bind_ok, WP.spec_ok]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      intro k
      simp only [part.inline_field, form, part.call.read, part.call.action, handle_eq, Std.bind_ok]
      generalize k.val = j
      match j with
      | 0 =>
        simp only [one, Std.bind_ok, WP.spec_ok]
        exact (.cell rfl (.one (.some (.arena head))))
      | 1 =>
        simp only [one, Std.bind_ok, WP.spec_ok]
        exact (.cell rfl (.one question))
      | 2 =>
        simp only [one, Std.bind_ok, WP.spec_ok]
        exact (.cell rfl (.one (.some (.arena (ct hk)))))
      | _ + 3 => exact (WP.spec_ok _).mpr .endOfSlots
    | NonNull =>
      cases read
      simp only [Full.Suffix.build, same]
      constructor
      · simp only [part.direct_header, form, part.call.header, part.info, context, Std.bind_ok, WP.spec_ok]
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      intro k
      simp only [part.inline_field, form, part.call.read, part.call.action]
      generalize k.val = j
      match j with
      | 0 =>
        simp only [one, Std.bind_ok, WP.spec_ok]
        exact (.cell rfl (.one (.some (.arena head))))
      | _ + 1 => exact (WP.spec_ok _).mpr .endOfSlots
  next => contradiction

end seedbed_typescript.parser.full.check_view
