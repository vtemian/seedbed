import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadPunctuation
import Proofs.TypeScript.Parser.FullRecord
import Spec.TypeScript.Full.AssignmentOperator
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.punctuation

open Spec.TypeScript

theorem assignment_kind_eq (k : token.TokenKind) :
    assignment_kind k = ok (Full.assignmentSelect (specTokenKind k)).isSome := by
  cases k <;> rfl

theorem read_assignment_operator_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_assignment_operator src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .assignment_operator ctx q.pos.val) ⦄ := by
  unfold read_assignment_operator
  split
  next he =>
    have zero : q.depth.val = 0 := by scalar_tac
    rw [zero, WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  next he =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_assignment_operator, Full.Read.assignmentOperatorReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hx : (specToken x).kind = specTokenKind x.kind := rfl
      simp only [specScan, hx, assignment_kind_eq, Std.bind_ok]
      cases hs : Full.assignmentSelect (specTokenKind x.kind) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      | some entry =>
        simp only [Option.isSome_some, ↓reduceIte]
        refine primary.record_spec (v := entry.op.node ctx (specSpan x.span)) h h32 ?_ rfl
        rw [full.decodeNode, ite_eq_left (reader.scanned_bounds (src := specSource src.src) (x := x) hi.symm)]
        simp only [Full.assignmentSelect_operator hs]
        rfl

theorem parse_assignment_operator_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_assignment_operator src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .assignment_operator ctx q.pos.val) ⦄ := by
  rw [parse_assignment_operator]
  simpa only [reader.Input.run_plain] using
    read_assignment_operator_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.punctuation
