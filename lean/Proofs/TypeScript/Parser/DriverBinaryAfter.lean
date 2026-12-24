import Proofs.TypeScript.Parser.DriverBinaryAfterLevel
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.binary

open Spec.TypeScript

theorem after_type_spec (src : reader.Input) (s t : full.Parser) (head : Head)
    (ctx : Initial.Context) (left : cursor.Read) (a : Full.Node) (first : Initial.Derivation)
    (start depth outer fuel : Nat) (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src depth)
    (hm : ctx.mode = specMode s.mode) (hc : head.context = full.project ctx)
    (hd : head.depth.val = depth) (saved : head.saved = s.log.live)
    (ext : full.Extends s t) (rel : left.Valid src.spec start t a left.stop.val)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (bound : src.spec.bytes.length - left.stop.val < fuel)
    (main : src.spec.bytes.length - left.stop.val < outer)
    (nextTail : OuterTail src s head ctx start depth outer) :
    after_type src t head left ⦃ next u => Delivers src (depth + 1) (cursorPost src start s
      (Initial.prependReply first (Full.afterTypeRest src.spec ctx
        (Full.Read.run (Full.incremental Full.driverRules) src.spec depth)
        a left.stop.val fuel (fun v q => Full.operatorRest src.spec ctx depth
          (head.level.ops ctx) (nodeRun src.spec depth head.level.operand ctx)
          v q outer)))) next u ⦄ := by
  induction fuel generalizing t left a first with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    have mode := hm.trans (congrArg specMode ext.1.symm)
    rw [Full.afterTypeRest_succ]
    unfold after_type
    apply WP.spec_bind (reader.scan_doc_spec src left.stop .Normal t.mode)
    intro item hs
    simp only [specGoal, ← mode] at hs
    rw [← hs]
    cases item with
    | Err e =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨ext, rfl⟩
    | Ok x =>
      have scan : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes left.stop.val .normal =
          .ok (specToken x) := hs.symm
      simp only [specScan, after_operand_eq, Std.bind_ok,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      cases selected : Full.afterTypeSelect (specToken x).kind with
      | none =>
        simp only [Option.map]
        exact nextTail t left a first ext rel ht main
      | some pair =>
        obtain ⟨level, op⟩ := pair
        simp only [Option.map, hc]
        step with record_operator_spec ctx op.op ext.2.1 h32 scan
          (Full.afterTypeSelect_token selected) as ⟨r, u, answer⟩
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
          rw [WP.spec_ok]
          apply Delivers.call (Nat.lt_succ_of_le hd.le)
            (ih u q (.Node (afterRule level)) ctx hd mode' (by cases level <;> rfl) more.2.1)
          intro result out stage
          have child := (post_after level (src := src.spec) (ctx := ctx)
            (d := head.depth.val) (pos := operator.span.stop.val)) stage
          rw [hd, ← opRel.1] at child
          simp only [show (specToken x).span.stop = x.span.stop.val by rfl]
          obtain ⟨advance, reply⟩ := child
          have all := grow.trans advance
          cases result with
          | Err err =>
            cases err with
            | Pending d =>
              simp only [resume, resume_binary, right, saved]
              apply WP.spec_bind (trace.Trace.rollback h all.2.1 all.2.2.2)
              rintro log ⟨ok, _, tokens⟩
              rw [WP.spec_ok]
              apply Delivers.done
              exact ⟨⟨all.1, ok, all.2.2.1, by simp [tokens]⟩, tokens, by rw [reply.2]; rfl⟩
            | Parse e =>
              cases e
              case Miss =>
                simp only [resume, resume_binary, right, ↓reduceIte, reply.2, Full.recoverExpression_miss]
                apply WP.spec_bind (missing_expression_spec src s out ctx operator.span.stop
                  (mode'.trans (congrArg specMode advance.1.symm)) all (depth := depth + 1))
                intro next done
                rw [WP.spec_ok]
                rw [← opRel.1] at done
                unfold Full.missingExpressionReply at done ⊢
                cases eq : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes x.span.stop.val .normal <;>
                  rw [eq] at done <;> exact done.cursor _
              all_goals
                simp only [resume, resume_binary, right, WP.spec_ok]
                apply Delivers.done
                refine ⟨all, ?_⟩
              case TooLarge => exact reply
              all_goals rw [reply]; rfl
          | Ok value =>
            obtain ⟨v, _, tr, hit, ok, tokens⟩ := reply
            have step := Full.afterType_progress scan selected hit
            have remaining := Full.afterType_remaining bound scan selected hit
            have nextMain := Nat.lt_trans
              (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le step.1 step.2) step.1) main
            have scanLe := (reader.scan_valid scan).1.1.bounds.1
            obtain ⟨p, unpacked, rhs⟩ := cursor.unpack_spec ok (by
              cases level with
              | powers => exact Full.Read.run_hit_le (r := .exponentiation_expression) hit
              | sums => exact Full.Read.run_hit_le (r := .multiplicative) hit
              | shifts => exact Full.Read.run_hit_le (r := .additive) hit)
            have lo := rel.start_le.trans (scanLe.trans rhs.lo)
            have root := (rel.lo.trans rel.gap).trans scanLe
            rw [hit, rhs.end_eq]
            simp only [resume, resume_binary, right, unpacked, Std.bind_ok, ↓reduceIte, hc, Full.recoverExpression, Initial.choiceReply,
              Full.prependReply_append]
            step with push_binary_spec ctx all.2.1 h32 (rel.node_rel.grow (more.trans advance))
              (opRel.grow advance) rhs.node_rel lo as ⟨added, final, bigger, same, built⟩
            rcases built with ⟨rfl, size⟩ | ⟨node, rfl, valid⟩
            · simp only [failed, Std.bind_ok, WP.spec_ok]
              exact Delivers.done ⟨all.trans bigger, Or.inl size⟩
            let last : Initial.Derivation :=
              ⟨specToken x :: tr.tokens, ⟨.relational, op.label.val, left.stop.val,
                p.stop.val⟩ :: tr.marks⟩
            have history : final.log.tokens.map specToken =
                s.log.tokens.map specToken ++ (first.append last).tokens := by
              simp [same, tokens, recorded, ht, last, Initial.Derivation.append]
            rw [rhs.end_eq] at remaining nextMain
            exact recur final ⟨node, p.stop⟩ _ (first.append last) (all.trans bigger)
              (rhs.normalized.replace root valid) history remaining nextMain

end seedbed_typescript.parser.driver.binary
