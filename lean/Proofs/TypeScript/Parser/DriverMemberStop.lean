import Proofs.TypeScript.Parser.FullTermSites
import Proofs.TypeScript.Parser.DriverTypeCursor
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.SignatureTailRun
import Spec.TypeScript.EvalTrace
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.signature

open Spec.TypeScript

def StopRel (src : Source) (pos : Nat) (_ : full.Parser) (p : Usize) (v stop : Nat) : Prop :=
  v = p.val ∧ stop = p.val ∧ pos ≤ p.val ∧ p.val ≤ src.length

theorem ahead_eq (k : token.TokenKind) : ahead k = ok (Full.signatureAhead (specTokenKind k)) := by
  simp only [ahead, kind_eq, Std.bind_ok, Full.signatureAhead, decide_eq_true_eq,
    show specTokenKind .LeftParen = .leftParen by rfl, show specTokenKind .Less = .less by rfl]
  by_cases left : specTokenKind k = .leftParen <;>
    by_cases angle : specTokenKind k = .less <;> simp [left, angle]

theorem stop_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx) (h : s.log.Valid) :
    stop src s q ⦃ r out => full.Post (StopRel src.spec q.pos.val) s r out
      (Full.memberStopReply src.spec ctx q.pos.val
        (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)) ⦄ := by
  rw [stop, Full.memberStopReply]
  apply WP.spec_bind (reader.scan_doc_spec src q.pos .Normal s.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes q.pos.val .normal = .ok (specToken x) := hs.symm
    have le := (reader.scan_valid scan).1.1.bounds
    have bound := le.1.trans le.2
    have eq : Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
        .type_member_terminator = Full.Read.run Full.grammar src.spec q.depth.val
          .type_member_terminator := Full.Read.incremental_available rfl
    simp only [specScan, eq]
    apply WP.spec_bind (terminator.read_type_member_terminator_spec src s q ctx hm h)
    rintro ⟨r, t⟩ ⟨ext, post⟩
    cases r with
    | Ok value =>
      obtain ⟨v, last, tr, hit, ⟨rfl, rfl⟩, seen⟩ := post
      have limits := (Initial.runFrom_safe (JavaScript.grammar src.spec.language)
        src.spec.bytes q.depth.val src.spec.entry
        .type_member_terminator ctx q.pos.val bound _ _ _ (Full.Read.run_hit hit)).bounds
      rw [hit]
      cases value <;> erw [WP.spec_ok] <;> exact ⟨ext, _, _, tr, rfl, ⟨rfl, rfl, limits⟩, seen⟩
    | Err e =>
      cases e
      case Miss =>
        rw [post.2, Full.memberEnd, hc]
        have probe : (full.project ctx).type_probe = ctx.flags.typeProbe := rfl
        rw [probe]
        cases ctx.flags.typeProbe <;> simp only [↓reduceIte, Bool.false_eq_true] <;> erw [WP.spec_ok]
        · exact ⟨ext, rfl⟩
        · exact ⟨ext, _, _, {}, rfl, ⟨rfl, rfl, Nat.le_refl _, bound⟩, by simp [post.1]⟩
      case TooLarge => erw [WP.spec_ok]; exact ⟨ext, post⟩
      all_goals
        erw [WP.spec_ok]
        refine ⟨ext, ?_⟩
        rw [post]
        rfl

end seedbed_typescript.parser.driver.signature
