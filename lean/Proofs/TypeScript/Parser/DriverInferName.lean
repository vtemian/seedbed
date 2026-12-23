import Proofs.TypeScript.Parser.DriverArrowKind
import Proofs.TypeScript.Parser.DriverPublish
import Spec.TypeScript.Full.InferTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.infer

open Spec.TypeScript

private theorem allowed_eq (ctx : Initial.Context) (k : token.TokenKind) (named : Bool) :
    allowed (full.project ctx) k named =
      ok (ctx.flags.typeProbe || specTokenKind k == .eof || named) := by
  simp only [allowed, full.project, kind_eq, Std.bind_ok, decide_eq_true_eq,
    show specTokenKind .Eof = .eof by rfl]
  cases ctx.flags.typeProbe <;> by_cases he : specTokenKind k = .eof <;>
    cases named <;> simp [he]

private theorem hole_spec (src : Source) (s : full.Parser) (ctx : Initial.Context) (pos : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (hi : pos.val ≤ src.length) :
    full.Parser.push s ⟨⟨pos, pos⟩, full.project ctx, .Identifier⟩ ⦃ r t =>
      full.NodePost src s r t (.hit
        (Full.Node.inContext ctx ⟨pos.val, pos.val⟩ .identifier (.derived .nil)) pos.val {}) ⦄ := by
  refine full.push_node_spec (.refl h) h32 ?_ rfl (by simp)
  rw [full.decodeNode, ite_eq_left (And.intro (Nat.le_refl _) hi)]
  rfl

theorem read_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_name src s q ⦃ r t => full.NodePost (specSource src) s r t
      (Full.inferNameReply (specSource src) ctx q.pos.val q.depth.val) ⦄ := by
  rw [read_name, Full.inferNameReply]
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have bounds := primary.scanned_bounds (x := x) hs.symm
    have order := (Initial.scan_valid (t := specToken x) hs.symm).1.1.bounds
    simp only [specScan, hc, arrow_probe.name_eq, allowed_eq, Std.bind_ok, Full.inferNameToken,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases (ctx.flags.typeProbe || specTokenKind x.kind == .eof ||
        Full.arrowName ctx (specTokenKind x.kind)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | true =>
      simp only [↓reduceIte]
      by_cases shallow : q.depth.val = 0
      · have zero : q.depth = 0#usize := UScalar.eq_of_val_eq shallow
        simp only [ite_eq_left zero, ite_eq_left shallow, WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      have nz : q.depth ≠ 0#usize := by scalar_tac
      rw [ite_eq_right nz, ite_eq_right shallow]
      cases Full.arrowName ctx (specTokenKind x.kind) with
      | true =>
        simp only [↓reduceIte]
        refine primary.record_spec h h32 ?_ rfl
        rw [full.decodeNode, ite_eq_left bounds]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, recover, hc,
          show (full.project ctx).type_probe = ctx.flags.typeProbe by rfl]
        cases ctx.flags.typeProbe with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        | true =>
          simp only [↓reduceIte, kind_eq, Std.bind_ok, decide_eq_true_eq,
            show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl]
          by_cases priv : specTokenKind x.kind = .privateIdentifier
          · simp only [ite_eq_left priv, Full.Leaf.hit, Full.privateLeaf]
            refine primary.record_spec h h32 ?_ rfl
            rw [full.decodeNode, ite_eq_left bounds]
            rfl
          · simp only [ite_eq_right priv]
            exact hole_spec (specSource src) s ctx q.pos h h32 (order.1.trans order.2)

end seedbed_typescript.parser.driver.infer
