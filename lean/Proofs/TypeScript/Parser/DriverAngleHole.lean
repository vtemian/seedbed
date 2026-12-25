import Proofs.TypeScript.Parser.DriverAngleItem
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.angle

open Spec.TypeScript
open list (Head)

variable {src : reader.Input} {s t : full.Parser} {depth fuel : Nat} {ctx : Initial.Context}
  {head : Head} {items : Initial.Items Full.Node} {first : Initial.Derivation} {site : Site}

private theorem hole_spec [src.Fresh] (ready : Ready src s t depth ctx head items first)
    (h32 : U32.max < Usize.max) (comma : token.Token)
    (step : head.items.span.stop.val < comma.span.stop.val ∧
      comma.span.stop.val ≤ src.spec.bytes.length) :
    hole t head comma ⦃ r u =>
      match r with
      | .Err e => e = .TooLarge ∧ full.Extends s u ∧
          (U32.max < u.nodes.val.length ∨ Usize.max ≤ u.log.slots.val.length)
      | .Ok after => after.start = head.start ∧ Ready src s u depth ctx after
          (Full.pushArray items (Full.Node.missingType ctx items.span.stop) comma.span.stop.val true)
          (first.append {tokens := [specToken comma]}) ⦄ := by
  let pos := head.items.span.stop
  let n : full.Node := ⟨⟨pos, pos⟩, head.context, .MissingTypeReference⟩
  have decode : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
      n = some (Full.Node.missingType ctx pos.val) := by
    rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) ready.valid.rel.bounds.2)]
    simp only [n, ready.context]
    rfl
  unfold hole
  apply WP.spec_bind (driver.push_spec ready.ext.2.1 h32 decode rfl)
  rintro ⟨r, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨v, rfl, rel⟩)⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨ready.ext.trans more, Or.inl size⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch]
  have ext := ready.ext.trans more
  step with trace.Trace.push_entries u.log comma more.2.1 as ⟨r, log, push⟩
  rcases push with ⟨rfl, rfl, max⟩ | ⟨rfl, hv, _, ht⟩
  · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨ext, Or.inr (max ▸ (show u.log.live.val ≤ u.log.slots.val.length from more.2.1))⟩
  simp only [Std.bind_ok]
  have grow := full.Extends.append_log (s := u) hv ht
  have valid := ready.valid.grow (more.trans grow)
  apply WP.spec_bind (list.append_spec src { u with log } head v comma.span.stop true valid
    (rel.grow grow).2.2 step.1 step.2)
  rintro after ⟨saved, start, level, context, flag, kept⟩
  rw [WP.spec_ok]
  refine ⟨start, ready.advance (more.trans grow) (stop := comma.span.stop.val)
    ⟨saved, start, level, context, flag, rfl, ?_⟩ ?_⟩
  · rw [ready.cursor]; exact kept
  · simp [ht, same]

theorem next_spec [src.Fresh] (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (fuel : Nat) : Recur src s depth site ctx fuel := by
  induction fuel with
  | zero =>
    intro t head items first ready bound
    exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    intro t head items first ready bound
    have probe : head.context.type_probe = ctx.flags.typeProbe := by rw [ready.context]; rfl
    rw [next, next_loop, probe]
    cases hp : ctx.flags.typeProbe with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact request_spec h ih ready bound recur (by simp [element, Full.angleItem, hp])
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (reader.scan_doc_spec src head.items.span.stop .Normal t.mode)
      intro item hs
      simp only [specGoal, ← ready.mode, ← ready.cursor] at hs
      have move : Full.ArrayProgress src.spec (read src depth ctx) := progress
      cases item with
      | Err e =>
        rw [rest, Full.commaCollect_step (Full.angleItem_progress move)]
        simp only [Full.angleItem, hp, ↓reduceIte, ← hs, specScan, ready.saved]
        exact rejected_lexical site e h ready.ext
      | Ok x =>
        have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes items.span.stop .normal =
            .ok (specToken x) := hs.symm
        simp only [kind_ne, Std.bind_ok, show specTokenKind .Comma = .comma by rfl]
        by_cases hk : specTokenKind x.kind = .comma
        case neg =>
          simp only [ite_eq_right hk, ↓reduceIte]
          exact request_spec h ih ready bound recur (by
            simp only [element, Full.angleItem, hp, scan, ↓reduceIte,
              show (specToken x).kind = specTokenKind x.kind by rfl, ite_eq_right hk])
        simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
        have comma : (specToken x).kind = .comma := hk
        have step := reader.scan_progress scan (by rw [comma]; decide)
        have remaining := Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step.1 step.2) step.1)
          (Nat.le_of_lt_succ bound)
        have entry : element src depth ctx items.span.stop =
            .hit (Full.Node.missingType ctx items.span.stop) items.span.stop {} := by
          simp [element, Full.angleItem, hp, scan, comma]
        rw [rest, Full.commaCollect_step (Full.angleItem_progress move)]
        unfold element at entry
        rw [entry]
        simp only [Full.angleHole_after items scan comma,
          show (Full.pushArray items (Full.Node.missingType ctx items.span.stop)
            (specToken x).span.stop true).trailingComma = true by rfl,
          ↓reduceIte, Goal, Full.prependReply_append]
        apply WP.spec_bind (hole_spec ready h32 x (ready.cursor ▸ step))
        rintro ⟨r, out⟩ result
        cases r with
        | Err e =>
          obtain ⟨rfl, ext, size⟩ := result
          simp only [failed, Std.bind_ok]
          erw [WP.spec_ok]
          exact Delivers.done ⟨ext, size⟩
        | Ok after =>
          obtain ⟨start, good⟩ := result
          rw [← start]
          exact recur out after _ _ good remaining

end seedbed_typescript.parser.driver.angle
