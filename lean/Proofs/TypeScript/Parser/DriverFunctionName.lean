import Proofs.TypeScript.Parser.DriverFunctionRequest
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.functions

open Spec.TypeScript


open function_signature

private theorem permits_eq (ctx : Initial.Context) (k : token.TokenKind) :
    permits (full.project ctx) k =
      ok (ctx.flags.declarationExport == some true ||
        Initial.NameRole.ordinary.accepts (specTokenKind k)) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Ordinary k)
  cases he : ctx.flags.declarationExport with
  | none => simp only [permits, full.project, he, eq, Std.bind_ok]; rfl
  | some value =>
    cases value <;> simp only [permits, full.project, he, eq, Std.bind_ok] <;> rfl

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context}
  {n : Name} {first : Initial.Derivation}

theorem name_spec (h : Ready src s t n.lead ctx n.anchor first) :
    let l := n.lead
    «name» src t.mode n ⦃ next => delivers src s l.q
      (Initial.prependReply first (Full.functionTailReply (specSource src) ctx n.anchor.val
        l.q.depth.val (calls src l.q) (n.value ctx))) next t ⦄ := by
  dsimp only
  rw [«name», Full.functionTailReply, Full.functionNameReply]
  have target := request_spec h
  have he : (n.value ctx).expression = n.lead.expression := rfl
  simp only [he]
  cases n.lead.expression with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact target
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Full.functionNameCheck]
    apply WP.spec_bind (scanner.scan_correct src n.anchor .Normal t.mode)
    intro item hs
    simp only [specGoal, ← h.mode] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    | Ok x =>
      simp only [specScan, h.context, permits_eq, Std.bind_ok,
        show (specToken x).kind = specTokenKind x.kind by rfl]
      cases (ctx.flags.declarationExport == some true ||
        Initial.NameRole.ordinary.accepts (specTokenKind x.kind)) with
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨h.ext, rfl⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact target

theorem tagged_name (h : Ready src s t n.lead ctx n.anchor first) :
    let l := n.lead
    «name» src t.mode n ⦃ next => delivers src s l.q
      (Initial.prependReply first (Full.functionTagged (specSource src) ctx l.q.pos.val
        l.q.depth.val (calls src l.q) l.expression l.isAsync n.star.isSome
        l.start.val (n.value ctx).modifiers (n.value ctx).star n.anchor.val)) next t ⦄ := by
  dsimp only
  rw [Full.functionTagged]
  have switch (owner : Rule) (label : String) (p : Nat) (a : Initial.Reply Full.Node) :
      Initial.prependReply first (Initial.markReply owner label p a) =
      Initial.markReply owner label p (Initial.prependReply first a) := by
    cases a <;> simp [Initial.markReply, Initial.prependReply, Initial.Derivation.append, h.unmarked]
  rw [switch]
  apply WP.spec_mono (name_spec h)
  intro k done
  exact Delivers.tagged _ _ _ done

end seedbed_typescript.parser.driver.functions
