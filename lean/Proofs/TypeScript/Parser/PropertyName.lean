import Proofs.TypeScript.Parser.Build
import Spec.TypeScript.Rules.Expressions
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.atom

open Spec.TypeScript Spec.TypeScript.Initial

private def accepts : TokenKind → Bool
  | .identifier | .kwNumber | .kwConst | .kwIf => true
  | _ => false

private theorem eval_property (src : Source) (ctx : Context) (pos : Nat) (goal : Goal)
    (owner : Rule) (call : Call Value) :
    eval src call ctx pos (Initial.propertyName (r := owner) goal) =
      match scan src pos goal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => if accepts t.kind then Parser.identifier t else .fail .miss := by
  simp only [Initial.propertyName, eval]
  cases scan src pos goal ctx.mode with
  | error => rfl
  | ok t =>
    rcases t with ⟨k, span, leading, goal, flags⟩
    cases k <;> rfl

theorem property_name_spec (src : Slice U8) (s : Parser) (pos : Usize) (goal : token.Goal)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (owner : Rule) (call : Call Value) :
    property_name src s pos goal ⦃ r out => NodePost (specSource src) s r out
      (eval (specSource src) call ⟨specMode s.mode⟩ pos.val
        (Initial.propertyName (r := owner) (specGoal goal))) ⦄ := by
  unfold property_name
  step as ⟨item, hi⟩
  rw [eval_property, ← hi]
  cases item with
  | Err e => simp [specScan, NodePost, Post, h]
  | Ok x =>
    apply WP.spec_bind (Pₘ := fun pair => pair = (x.kind, accepts (specToken x).kind))
    · rcases x with ⟨k, span, leading, goal, flags⟩
      cases k <;> rw [WP.spec_ok] <;> rfl
    rintro _ rfl
    cases hk : accepts (specToken x).kind with
    | false => simp [specScan, hk, NodePost, Post, h]
    | true =>
      have he : (specToken x).kind ≠ .eof := by
        intro he
        rw [he] at hk
        contradiction
      simp [specScan, hk]
      step with trace.Trace.trace_push_spec s.log x h as ⟨r, log, hp⟩
      rcases hp with ⟨rfl, rfl, hl⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          NodePost, Post, h, hl]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      apply Parser.parser_node_hit _ s { s with log } _ _ _ _ h32 rfl hv (by simp)
      · rw [ht]
        exact List.prefix_append ..
      · simp [ht]
      · have hb := (scan_valid (t := specToken x) hi.symm).1
        have hlo : x.span.start.val < x.span.stop.val := by simpa [he] using! hb.2.2
        have hhi : x.span.stop.val ≤ (specSource src).length := hb.1.bounds.2
        simp [decodeNode, decodeKind, hlo.le, hhi, specToken]

end seedbed_typescript.parser.atom
