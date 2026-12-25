import Proofs.TypeScript.Parser.DriverJSDocVariadic
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_type

open Spec.TypeScript

abbrev operandReply (src : reader.Input) (head : Head) (ctx : Initial.Context)
    (dots : Option token.Token) :=
  calls src head .type_or_predicate ctx (operandPos head dots).val

abbrev operandResult (src : reader.Input) (head : Head) (ctx : Initial.Context)
    (dots : Option token.Token) :=
  finish src head ctx (marked head ctx dots (operandReply src head ctx dots))

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
    {dots : Option token.Token} {r : Reply}

private theorem finish_hit {value : Full.Node} {p : Nat} {tr : Initial.Derivation} :
    finish src head ctx (.hit value p tr) =
      Initial.prependReply tr (Full.jsdocEqual (inside src head) ctx value p) := by
  rw [finish, Initial.bindReply]
  cases Full.jsdocEqual (inside src head) ctx value p <;> rfl

private theorem operand_spec [src.Fresh] (a : Ready src s head ctx)
    (ext : full.Extends s t) (pre : Leading s t head dots)
    (post : cursorPost src (operandPos head dots).val t (operandReply src head ctx dots) r u) :
    operand src u head (dots.map (·.span)) r ⦃ next out =>
      Complete src s head (operandResult src head ctx dots) next out ⦄ := by
  obtain ⟨more, result⟩ := post
  have grow := ext.trans more
  unfold operandResult
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [operand, pending, a.saved]
      apply WP.spec_bind (trace.Trace.rollback_entries a.valid grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      refine ⟨_, rfl, ⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, ?_⟩
      rw [result.2]
      cases dots <;> rfl
    | Parse e =>
      cases e <;> simp only [operand]
      case Miss =>
        rw [result.2]
        cases dots with
        | none =>
          simp only [Option.map_none, failed, Std.bind_ok, WP.spec_ok]
          exact ⟨_, rfl, grow, result.1.trans pre, rfl⟩
        | some d =>
          simp only [Option.map_some, failed, Std.bind_ok, WP.spec_ok]
          exact ⟨_, rfl, grow, rfl⟩
      all_goals rw [WP.spec_ok]; refine ⟨_, rfl, grow, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; cases dots <;> rfl
  | Ok x =>
    obtain ⟨value, stop, tr, hit, rel, tokens⟩ := result
    have le := Full.Read.run_hit_le (r := .type_or_predicate) hit
    obtain ⟨item, unpack, valid⟩ := cursor.unpack_spec rel le
    rw [hit, marked_hit, finish_hit]
    simp only [operand, unpack, Std.bind_ok]
    apply WP.spec_bind (a.variadic_spec pre grow valid)
    rintro ⟨v, w⟩ ⟨built, same, (⟨rfl, size⟩ | ⟨ty, rfl, ready⟩)⟩
    · simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      exact ⟨_, rfl, grow.trans built, Or.inl size⟩
    rw [ready.end_eq]
    exact a.optional_spec (grow.trans built) ready.normalized
      (by rw [same]; exact pre.tokens tokens _)

theorem Ready.call_operand [src.Fresh] (a : Ready src s head ctx) (ext : full.Extends s t)
    (pre : Leading s t head dots)
    (stable : Full.Read.StableReply src.spec.bytes ctx.mode (operandResult src head ctx dots)) :
    returns src s head ctx (operandResult src head ctx dots)
      (.Doc (.Node .TypeOrPredicate) { head.q with pos := operandPos head dots }
        (.Types (.DocTyped head (dots.map (·.span)))) head.q.pos) t := by
  let child : full.Request := { head.q with pos := operandPos head dots }
  apply Delivers.doc (Nat.lt_succ_self _)
    (a.children t child (.Node .TypeOrPredicate) ctx rfl (a.modeAt ext) a.context ext.2.1)
  intro r u post
  change cursorPost src (operandPos head dots).val t
    (Full.Read.run (Full.incremental Full.driverRules) (src.entered head.q.pos).spec
      head.q.depth.val .type_or_predicate ctx (operandPos head dots).val) r u at post
  rw [reader.Input.entered_spec] at post
  rw [resume, resume_type, after_operand]
  apply WP.spec_bind (operand_spec a ext pre post)
  rintro ⟨k, out⟩ ⟨answer, rfl, done⟩
  simp only [a.saved]
  exact leave_spec (src := src) a.valid (a.modeAt done.1) stable done

end seedbed_typescript.parser.driver.jsdoc_type
