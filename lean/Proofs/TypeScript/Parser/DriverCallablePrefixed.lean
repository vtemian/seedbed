import Proofs.TypeScript.Parser.DriverCallableParameters
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.callable

open Spec.TypeScript

private theorem missing_parameters (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (origin : Full.CallableOrigin) (types : Option Full.Delimited)
    (pos : Usize) (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.lead.q.depth.val)
    (saved : head.lead.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t ctx origin types pos.val)
    (pref : origin.afterPrefix types = true) (hi : pos.val ≤ (specSource src).length)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    let items : full.Items := ⟨⟨pos, pos⟩, alloc.vec.Vec.new full.NodeId, false⟩
    let ps : Full.Delimited := ⟨⟨pos.val, pos.val⟩, ⟨⟨pos.val, pos.val⟩, [], false⟩⟩
    result src t ⟨head, items⟩ pos ⦃ next u => Delivers src (head.lead.q.depth.val + 1)
      (cursorPost src head.lead.q.pos.val s (Full.callableAfterParameters (specSource src) ctx head.lead.q.pos.val pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val)
        origin types first (.hit ps pos.val {}))) next u ⦄ := by
  intro items ps
  have ids : full.Resolved (specSource src) t items.values.val [] := rfl
  have fields : Tail.Valid (specSource src) t ctx ⟨head, items⟩ origin types ps :=
    ⟨valid.context, valid.site, valid.start ps pref, valid.typeParameters,
      ids.toItems (items := items) (Nat.le_refl _) hi⟩
  have ready : Returning src s t ⟨head, items⟩ ctx origin types ps pos.val (first.append {}) pos :=
    ⟨hm, h, h32, ih, saved, ext, fields, valid.anchor, valid.lo pref, hi, valid.lower,
      by simp [Initial.Derivation.append, ht]⟩
  exact result_spec ready

theorem prefixed_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (origin : Full.CallableOrigin) (types : Option Full.Delimited)
    (pos : Usize) (first : Initial.Derivation) (hm : ctx.mode = specMode t.mode)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src head.lead.q.depth.val)
    (saved : head.lead.saved = s.log.live) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t ctx origin types pos.val)
    (pref : origin.afterPrefix types = true)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    prefixed src t head pos ⦃ next u => Delivers src (head.lead.q.depth.val + 1)
      (cursorPost src head.lead.q.pos.val s (Full.callableRun (specSource src) ctx head.lead.q.pos.val pos.val
        (Initial.run (Full.incremental Full.driverRules) (specSource src) head.lead.q.depth.val)
        origin types first)) next u ⦄ := by
  have probe : head.lead.q.context.type_probe = ctx.flags.typeProbe := by rw [valid.context]; rfl
  rw [prefixed, Full.callableRun, Full.callableParametersReply, pref]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    have bounds := (Initial.scan_valid (t := specToken x) hs.symm).1.1.bounds
    have hi := bounds.1.trans bounds.2
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftParen = .leftParen by rfl]
    by_cases left : specTokenKind x.kind = .leftParen
    · simp only [ite_eq_left left]
      apply WP.spec_bind (parameters_spec src s t head ctx origin types pos first
        hm h h32 ih saved ext valid hi ht)
      intro next done
      rw [WP.spec_ok]
      exact done
    simp only [ite_eq_right left, probe, Bool.true_and]
    cases ctx.flags.typeProbe with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | true =>
      simp only [↓reduceIte]
      exact missing_parameters src s t head ctx origin types pos first hm h h32 ih saved ext valid
        pref hi ht

end seedbed_typescript.parser.driver.callable
