import Proofs.TypeScript.Parser.DriverObjectMethod
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_function

open Spec.TypeScript object_entry

inductive Groups (src : Source) (t : full.Parser) (pos : Nat) :
    Option full.Items → Modifiers → Prop where
  | none : Groups src t pos none none
  | some {items : full.Items} {v : Initial.Items Full.Node} {p : Nat}
      (rel : full.ItemsRel src t items v items.span.stop.val)
      (head : v.values.head?.map (·.span.start) = some p)
      (bound : p ≤ pos) :
      Groups src t pos (some items) (some v)

variable {src : reader.Input} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {mods : Modifiers} {ms : Option full.Items} {first : Initial.Derivation} {start : Usize}

theorem Groups.resolve {src : Source} {pos : Nat} (h : Groups src t pos ms mods) :
    Mods src t ms mods := by
  cases h with
  | none => rfl
  | some rel => exact Option.map_eq_some_iff.mpr ⟨_, rel.2, rfl⟩

theorem async_eq (hc : q.context = full.project ctx)
    (groups : Groups src.spec t q.pos.val ms mods) :
    is_async t q ms = ok (Full.methodAsync ctx mods) := by
  simp only [is_async, hc, full.project, Full.methodAsync]
  cases ctx.flags.classMember with
  | some => rfl
  | none =>
    cases groups with
    | none => rfl
    | some rel => exact groups_static.async_spec rel

private theorem star_low {x : token.Token}
    (low : Lower src.spec ctx start q.pos.val)
    (hit : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken x)) :
    start.val ≤ x.span.stop.val := by
  rcases low with lo | ⟨first, eq, rfl⟩
  · exact lo.trans (reader.scan_valid hit).1.1.bounds.1
  rw [hit] at eq
  have same := congrArg (fun r : Token => r.span.start) (ScanResult.ok.inj eq)
  exact (show first.span.start.val = x.span.start.val from same.symm).le.trans
    (reader.scanned_bounds (x := x) hit).1

theorem method_spec [src.Fresh] (h : Ready src s t q ctx first)
    (groups : Groups src.spec t q.pos.val ms mods)
    (low : Lower src.spec ctx start q.pos.val) (pos : Nat) :
    method src t q (s.log.live, start) ms ⦃ next u => Nodes src s q
      (Full.methodSelected src.spec ctx pos q.depth.val (call src q)
        start.val mods q.pos.val first) next u ⦄ := by
  simp only [method, async_eq h.context groups, Std.bind_ok, Full.methodSelected, Full.importToken]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err err =>
    simp only [specScan, Nodes, methodMarked]
    exact call_method h groups.resolve low (Full.methodAsync ctx mods) none
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Star = .star by rfl]
    by_cases hk : specTokenKind x.kind = .star
    case neg =>
      simp only [ite_eq_right hk, Nodes, methodMarked]
      exact call_method h groups.resolve low (Full.methodAsync ctx mods) none
    simp only [ite_eq_left hk, Nodes, methodMarked]
    step with trace.Trace.push_entries t.log x h.ext.2.1 as ⟨r, log, push⟩
    rcases push with ⟨rfl, rfl, top⟩ | ⟨rfl, valid, _, tokens⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, Or.inr (top ▸ (show t.log.live.val ≤ t.log.slots.val.length
        from h.ext.2.1))⟩
    have more : full.Extends t {t with log} := full.Extends.append_log valid tokens
    have h' := (h.grow more (tr := {tokens := [specToken x]})
      (by simp [driver.groups.recorded, tokens])).atPos x.span.stop
    have lower : Lower src.spec ctx start x.span.stop.val := Or.inl (star_low low hs.symm)
    exact call_method h' (groups.resolve.grow more) lower (Full.methodAsync ctx mods) (some x.span)

end seedbed_typescript.parser.driver.object_function
