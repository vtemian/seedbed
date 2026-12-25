import Proofs.TypeScript.Parser.DriverCursorRead
import Proofs.TypeScript.Parser.DriverInferEmit
import Proofs.TypeScript.Parser.TokenEq
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.infer

open Spec.TypeScript

private theorem outer_question_eq (ctx : Initial.Context) (k : token.TokenKind) :
    outer_question (full.project ctx) k =
      ok (ctx.flags.allowConditionalType && specTokenKind k == .question) := by
  simp only [outer_question, full.project, kind_eq,
    show specTokenKind .Question = .question by rfl]
  cases ctx.flags.allowConditionalType with
  | false => rfl
  | true =>
    apply congrArg (fun b : Bool => ok b)
    apply Bool.eq_iff_iff.mpr
    simp

theorem operand_eq (q : full.Request) (ctx : Initial.Context)
    (hc : q.context = full.project ctx) :
    operand q = ok {q with context := full.project (ctx.enter .conditionalBound)} := by
  simp only [operand, hc]
  rfl

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {keyword : Token} {ident : Full.Node} {first : Initial.Derivation}

theorem Ready.finish_spec [src.Fresh] (h : Ready src s t head ctx keyword ident first)
    (kw : token.Token) (p : cursor.Read) (v : Full.Node) (tr : Initial.Derivation)
    (more : full.Extends t u) (means : full.Means src.spec u p.node.id v)
    (lo : head.ident.span.stop.val ≤ p.stop.val)
    (hi : p.stop.val ≤ src.spec.bytes.length)
    (tokens : trace.view u.log.entries =
      trace.view t.log.entries ++ (Full.HintReport.atom (specToken kw) ++ tr.observed)) :
    finish src u head p ⦃ next out => Delivers src (head.q.depth.val + 1) (nodePost src s
      (answer head ctx keyword ident first
        (Full.inferBoundFinish src.spec ctx head.ident.span.stop.val (specToken kw)
          (.hit v p.stop.val tr)))) next out ⦄ := by
  simp only [finish, Full.inferBoundFinish, Initial.cutReply]
  apply WP.spec_bind (reader.scan_doc_spec src p.stop .Normal u.mode)
  intro item hs
  simp only [specGoal, more.1, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext.trans more, rfl⟩
  | Ok x =>
    simp only [specScan, h.context, outer_question_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    cases (ctx.flags.allowConditionalType && specTokenKind x.kind == .question) with
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (h.rewind more)
      intro log ready
      exact ready.bare_spec
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact h.emit_spec (some p.node.id) (some v) p.stop
        ⟨specToken kw :: tr.tokens,
          ⟨.infer_type, "constraint", head.ident.span.stop.val, p.stop.val⟩ :: tr.marks⟩
        more (Option.map_eq_some_iff.mpr ⟨v, means, rfl⟩) lo hi tokens

end seedbed_typescript.parser.driver.infer
