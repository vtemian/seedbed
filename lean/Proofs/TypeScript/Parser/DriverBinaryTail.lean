import Proofs.TypeScript.Parser.DriverBinaryLevel
import Proofs.TypeScript.Parser.DriverBinaryPublish
import Proofs.TypeScript.Parser.DriverBinaryFallback
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

theorem tail_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (left : cursor.Read) (a : Full.Node) (first : Initial.Derivation)
    (start depth fuel : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (rel : left.Valid src.spec start t a left.stop.val)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (bound : src.spec.bytes.length - left.stop.val < fuel) :
    tail src t head left ⦃ next u => Delivers src (depth + 1) (cursorPost src start s
      (Initial.prependReply first (Full.operatorRest src.spec ctx depth (head.level.ops ctx)
        (nodeRun src.spec depth head.level.operand ctx) a left.stop.val fuel))) next u ⦄ := by
  induction fuel generalizing t left a first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have progress : Full.ArrayProgress src.spec
        (nodeRun src.spec depth head.level.operand ctx) := operand_progress head.level
    rw [Full.operatorRest_succ progress]
    unfold tail
    apply WP.spec_bind (reader.scan_doc_spec src left.stop .Normal t.mode)
    intro item hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    | Ok x =>
      have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes left.stop.val .normal =
          .ok (specToken x) := hs.symm
      have allowed : head.context.allow_in = ctx.flags.allowIn := by rw [hc]; rfl
      simp only [specScan, allowed, accepts_eq _ _ ctx, Std.bind_ok,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      cases selected : (head.level.ops ctx).find? (fun op => (specToken x).kind == op.op.token) with
      | none =>
        simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
        exact fallback_spec src s t head ctx left a first x start depth fuel h h32 ih hm hc hd saved
          ext rel ht bound scan recur
      | some op =>
        have picked := List.find?_some selected
        simp only [Option.isSome, ↓reduceIte, hc,
          escaped_eq head.level x op.op (eq_of_beq picked), Std.bind_ok]
        cases Full.operatorEscaped (rule.decode (.Node head.level.rule)) op.op (specToken x)
        case true =>
          simp only [↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨ext, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        step with record_operator_spec ctx op.op ext.2.1 h32 scan
          (eq_of_beq picked) as ⟨r, u, answer⟩
        obtain ⟨more, post⟩ := answer
        have grow := ext.trans more
        cases r with
        | Err e =>
          simp only [failed, Std.bind_ok, WP.spec_ok]
          apply Delivers.done
          refine ⟨grow, ?_⟩
          cases e
          case TooLarge => exact post
          case Miss => cases post.2
          all_goals cases post
        | Ok operator =>
          obtain ⟨_, _, _, hit, opRel, recorded⟩ := post
          cases hit
          let q : full.Request := ⟨operator.span.stop, head.depth, full.project ctx⟩
          have mode' := mode.trans (congrArg specMode more.1.symm)
          simp only [operand_eq, Std.bind_ok, WP.spec_ok]
          apply Delivers.call (Nat.lt_succ_of_le hd.le)
            (ih u q (.Node head.level.operand) ctx hd mode' (by cases head.level <;> rfl) more.2.1)
          intro result out stage
          have child := (post_operand (src := src.spec) (ctx := ctx)
            (d := head.depth.val) (pos := operator.span.stop.val) head.level) stage
          rw [hd, ← opRel.1] at child
          simp only [show (specToken x).span.stop = x.span.stop.val by rfl]
          obtain ⟨advance, reply⟩ := child
          have all := grow.trans advance
          cases result with
          | Err err =>
            cases err with
            | Pending d =>
              simp only [resume, resume_binary, right, saved]
              apply WP.spec_bind (trace.Trace.rollback_entries h all.2.1 all.2.2.2)
              rintro log ⟨ok, _, tokens⟩
              rw [WP.spec_ok]
              apply Delivers.done
              exact ⟨⟨all.1, ok, all.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
            | Parse e =>
              cases e
              case Miss =>
                simp only [resume, resume_binary, right, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
                apply Delivers.done
                exact ⟨all, by rw [reply.2, opRel.1]; rfl⟩
              all_goals
                simp only [resume, resume_binary, right, WP.spec_ok]
                apply Delivers.done
                refine ⟨all, ?_⟩
              case TooLarge => exact reply
              all_goals rw [reply]; rfl
          | Ok value =>
            obtain ⟨v, _, tr, hit, ok, tokens⟩ := reply
            have remaining := Full.binaryOperator_remaining (src := src.spec)
              progress bound scan selected hit
            have scanLe := (reader.scan_valid scan).1.1.bounds.1
            obtain ⟨p, unpacked, rhs⟩ := cursor.unpack_spec ok (nodeRun_le hit)
            have lo := rel.start_le.trans (scanLe.trans rhs.lo)
            have root := (rel.lo.trans rel.gap).trans scanLe
            rw [hit, rhs.end_eq]
            simp only [resume, resume_binary, right, unpacked, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hc, Initial.cutReply, Full.prependReply_append]
            step with push_binary_spec ctx all.2.1 h32 (rel.node_rel.grow (more.trans advance))
              (opRel.grow advance) rhs.node_rel lo as ⟨added, final, bigger, same, built⟩
            rcases built with ⟨rfl, size⟩ | ⟨node, rfl, valid⟩
            · simp only [failed, Std.bind_ok, WP.spec_ok]
              apply Delivers.done
              exact ⟨all.trans bigger, Or.inl size⟩
            let last : Initial.Derivation :=
              ⟨specToken x :: tr.tokens, ⟨rule.decode (.Node head.level.rule), op.label.val,
                left.stop.val, p.stop.val⟩ :: tr.marks⟩
            have history : trace.view final.log.entries =
                trace.view s.log.entries ++ (first.append last).observed := by
              have quiet : rule.decode (.Node head.level.rule) ≠ .left_hand_side ∧
                  rule.decode (.Node head.level.rule) ≠ .import_type := by
                cases head.level <;> decide
              simp [same, tokens, recorded, ht, last, quiet.1, quiet.2]
            rw [rhs.end_eq] at remaining
            exact recur final ⟨node, p.stop⟩ _ (first.append last) (all.trans bigger)
              (rhs.normalized.replace root valid) history remaining

end seedbed_typescript.parser.driver.binary
