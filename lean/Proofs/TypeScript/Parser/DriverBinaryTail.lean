import Proofs.TypeScript.Parser.DriverBinaryLevel
import Proofs.TypeScript.Parser.DriverBinaryPublish
import Proofs.TypeScript.Parser.DriverBinaryFallback
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

theorem tail_spec (src : Slice U8) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (left : full.Parsed) (a : Full.Node) (first : Initial.Derivation)
    (depth fuel : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (rel : full.NodeRel (specSource src) t left a left.span.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : (specSource src).length - left.span.stop.val < fuel) :
    tail src t head left ⦃ next u => Delivers src (depth + 1) (nodePost src s
      (Initial.prependReply first (Full.operatorRest (specSource src) ctx depth (head.level.ops ctx)
        (nodeRun (specSource src) depth head.level.operand ctx) a left.span.stop.val fuel))) next u ⦄ := by
  induction fuel generalizing t left a first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    have progress : Full.ArrayProgress (specSource src)
        (nodeRun (specSource src) depth head.level.operand ctx) := operand_progress head.level
    rw [Full.operatorRest_succ progress]
    unfold tail
    apply WP.spec_bind (scanner.scan_correct src left.span.stop .Normal t.mode)
    intro item hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      apply Delivers.done
      exact ⟨ext, rfl⟩
    | Ok x =>
      have scan : Initial.scan (specSource src) left.span.stop.val .normal ctx.mode =
          .ok (specToken x) := hs.symm
      have allowed : head.context.allow_in = ctx.flags.allowIn := by rw [hc]; rfl
      simp only [specScan, allowed, accepts_eq _ _ ctx, Std.bind_ok,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      cases selected : (head.level.ops ctx).find? (fun op => (specToken x).kind == op.op.token) with
      | none =>
        simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
        exact fallback_spec src s t head ctx left a first x depth fuel h h32 ih hm hc hd saved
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
            (ih u q (.Node head.level.operand) ctx hd mode' rfl more.2.1)
          intro result out stage
          have child := (post_operand (src := specSource src) (ctx := ctx)
            (d := head.depth.val) (pos := operator.span.stop.val) head.level).mp stage
          rw [hd, ← opRel.1] at child
          simp only [show (specToken x).span.stop = x.span.stop.val by rfl]
          obtain ⟨advance, reply⟩ := child
          have all := grow.trans advance
          cases result with
          | Err err =>
            cases err with
            | Pending d =>
              simp only [resume, right, saved]
              apply WP.spec_bind (trace.Trace.rollback h all.2.1 all.2.2.2)
              rintro log ⟨ok, _, tokens⟩
              rw [WP.spec_ok]
              apply Delivers.done
              exact ⟨⟨all.1, ok, all.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
            | Parse e =>
              cases e
              case Miss =>
                simp only [resume, right, Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
                apply Delivers.done
                exact ⟨all, by rw [reply.2, opRel.1]; rfl⟩
              all_goals
                simp only [resume, right, WP.spec_ok]
                apply Delivers.done
                refine ⟨all, ?_⟩
              case TooLarge => exact reply
              all_goals rw [reply]; rfl
          | Ok value =>
            obtain ⟨v, _, tr, hit, ⟨p, rfl, rfl, span, means⟩, tokens⟩ := reply
            have step := Full.binaryOperator_progress progress scan selected hit
            have remaining := Full.binaryOperator_remaining progress bound scan selected hit
            have lo := rel.2.2.bounds.1
            rw [rel.2.1] at lo
            have rhs : full.NodeRel (specSource src) out p v p.span.stop.val := ⟨rfl, span, means⟩
            rw [hit]
            simp only [resume, right, Bool.false_eq_true, ↓reduceIte, hc, Initial.cutReply, Full.prependReply_append]
            step with push_binary_spec ctx all.2.1 h32 (rel.grow (more.trans advance))
              (opRel.grow advance) rhs (lo.trans step.1.le) as ⟨added, final, bigger, same, built⟩
            rcases built with ⟨rfl, size⟩ | ⟨node, rfl, valid⟩
            · simp only [failed, Std.bind_ok, WP.spec_ok]
              apply Delivers.done
              exact ⟨all.trans bigger, Or.inl size⟩
            let last : Initial.Derivation :=
              ⟨specToken x :: tr.tokens, ⟨rule.decode (.Node head.level.rule), op.label.val,
                left.span.stop.val, p.span.stop.val⟩ :: tr.marks⟩
            have history : final.log.tokens.map specToken =
                s.log.tokens.map specToken ++ (first.append last).tokens := by
              simp [same, tokens, recorded, ht, last, Initial.Derivation.append]
            have next := recur final node _ (first.append last) (all.trans bigger)
              ⟨rfl, valid.2⟩ history (by rw [← valid.1]; exact remaining)
            rw [← valid.1] at next
            exact next

end seedbed_typescript.parser.driver.binary
