import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.FullRecord
import Spec.TypeScript.Full.PropertyNameRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.key

open Spec.TypeScript

theorem property_literal_spec (x : token.Token) (ctx : Initial.Context) (src : Source)
    (t : full.Table) (hb : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.length) :
    match Full.propertyLiterals.find? (fun leaf => (specToken x).kind == leaf.token) with
    | none => property_literal x.kind x.flags.braced = ok none
    | some leaf => ∃ k, property_literal x.kind x.flags.braced = ok (some k) ∧
        full.decodeNode src t ⟨x.span, full.project ctx, k⟩ =
          some (.inContext ctx (specSpan x.span) leaf.kind (leaf.fields (specToken x))) := by
  have hx : (specToken x).kind = specTokenKind x.kind := rfl
  simp only [property_literal, kind_eq, Std.bind_ok, decide_eq_true_eq, hx,
    show specTokenKind .NumericLiteral = .numericLiteral by rfl,
    show specTokenKind .BigIntLiteral = .bigIntLiteral by rfl,
    show specTokenKind .StringLiteral = .stringLiteral by rfl]
  generalize specTokenKind x.kind = k
  by_cases hd : k = .numericLiteral
  · subst k
    exact ⟨.NumericLiteral, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  by_cases hb' : k = .bigIntLiteral
  · subst k
    exact ⟨.BigIntLiteral, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  by_cases hs : k = .stringLiteral
  · subst k
    exact ⟨.StringLiteral x.flags.braced, rfl, by rw [full.decodeNode, ite_eq_left hb]; rfl⟩
  simp [Full.propertyLiterals, Full.numericLeaf, Full.bigintLeaf, Full.stringLeaf,
    hd, hb', hs]

theorem property_name_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    property_name src s q ⦃ next t => Delivers src (q.depth.val + 1) (nodePost src s
      (Full.Read.run (Full.incremental Full.driverRules) src.spec
        (q.depth.val + 1) .property_name ctx q.pos.val)) next t ⦄ := by
  rw [Full.run_incremental_property_name _ rfl, Full.propertyNameReply]
  unfold property_name
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have hb := reader.scanned_bounds (x := x) hi.symm
    have lookup := property_literal_spec x ctx _ (full.decode src.spec s.nodes.val) hb
    cases hl : Full.propertyLiterals.find? (fun leaf => (specToken x).kind == leaf.token) with
    | some leaf =>
      rw [hl] at lookup
      obtain ⟨k, hk, hd⟩ := lookup
      simp only [specScan, hl, hk, hc, Std.bind_ok, Full.Leaf.hit]
      step with primary.record_spec (x := x) (marks :=
        [⟨.property_name, leaf.label.val, q.pos.val, x.span.stop.val⟩]) h h32 hd rfl as ⟨r, out, answer⟩
      obtain ⟨ext, post⟩ := answer
      cases r with
      | Err e =>
        simp only [failed, Std.bind_ok, WP.spec_ok]
        apply Delivers.done
        exact ⟨ext, post⟩
      | Ok p =>
        rw [WP.spec_ok]
        apply Delivers.done
        obtain ⟨n, stop, tr, hit, relation, tokens⟩ := post
        exact ⟨ext, n, stop, tr, hit, ⟨p, rfl, relation⟩, tokens⟩
    | none =>
      rw [hl] at lookup
      change property_literal x.kind x.flags.braced = ok none at lookup
      simp only [specScan, hl, lookup, Std.bind_ok, WP.spec_ok]
      refine Delivers.choice (ih s q (.Node .ComputedName) ctx rfl hm hc h) ?_
      intro t ext _
      have ht := hm.trans (congrArg specMode ext.1.symm)
      simp only [retry, WP.spec_ok]
      refine Delivers.choice (ih t q (.Node .PrivateName) ctx rfl ht hc ext.2.1) ?_
      intro u more _
      have hu := ht.trans (congrArg specMode more.1.symm)
      simp only [retry, WP.spec_ok]
      exact Delivers.forward (ih u q (.Node .PropertyIdentifier) ctx rfl hu hc more.2.1)

end seedbed_typescript.parser.driver.key
