import Proofs.TypeScript.Parser.DriverLoop
import Proofs.TypeScript.Parser.DriverYieldWrap
import Spec.TypeScript.Full.YieldRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.yield_expression

open Spec.TypeScript

def operandPos : Operand → Usize
  | .Direct pos => pos
  | .Delegate span => span.stop

theorem operand_pos_eq (o : Operand) : o.pos = ok (operandPos o) := by
  cases o <;> rfl

def savedHead (s : full.Parser) (ctx : Initial.Context) (keyword : token.Token)
    (star : Option token.Token) : Head :=
  ⟨s.log.live, keyword.span.start, full.project ctx,
    match star with
    | none => .Direct keyword.span.stop
    | some x => .Delegate x.span⟩

variable {src : Slice U8} {s t u : full.Parser} {depth pos : Nat} {ctx : Initial.Context}
  {keyword : token.Token} {star : Option token.Token} {r : Reply} {child : Initial.Reply Full.Node}

private theorem saved_bounds
    (bounds : ∀ x, star = some x →
      x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ (specSource src).length) :
    ∀ span, (savedHead s ctx keyword star).operand = .Delegate span →
      span.start.val ≤ span.stop.val ∧ span.stop.val ≤ (specSource src).length := by
  intro span eq
  cases star with
  | none => cases eq
  | some x =>
    cases eq
    exact bounds x rfl

private def markedTrace (pos stop : Nat) (keyword : token.Token) (star : Option token.Token)
    (tr : Initial.Derivation) : Initial.Derivation :=
  ⟨(specToken keyword :: (star.map specToken).toList) ++ tr.tokens,
    ⟨.yield_expression, if star.isSome then "delegate" else "value", pos, stop⟩ :: tr.marks⟩

private theorem finish_hit {v : Full.Node} {p : full.Parsed} {stop : Nat} {tr : Initial.Derivation}
    (h32 : U32.max < Usize.max) (grow : full.Extends s u)
    (tokens : u.log.tokens.map specToken =
      s.log.tokens.map specToken ++ (markedTrace pos stop keyword star tr).tokens)
    (bounds : ∀ x, star = some x →
      x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ (specSource src).length)
    (lo : keyword.span.start.val ≤ stop) (rel : full.NodeRel (specSource src) u p v stop) :
    wrap u (savedHead s ctx keyword star) p ⦃ next out => Delivers src depth (fun reply state =>
      dispatch.StagePost (NodeValue (specSource src)) s reply state
        (Full.yieldFinish ctx pos (specToken keyword) (star.map specToken) (.hit v stop tr))) next out ⦄ := by
  apply WP.spec_mono (wrap_spec (savedHead s ctx keyword star) ctx grow.2.1 h32 rfl
    rel lo (saved_bounds bounds))
  rintro ⟨next, out⟩ ⟨ext, log, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩
  · apply Delivers.done
    exact ⟨grow.trans ext, Or.inl size⟩
  · apply Delivers.done
    refine ⟨grow.trans ext, wrapped ctx (savedHead s ctx keyword star) v, stop,
      markedTrace pos stop keyword star tr, ?_, ⟨item, rfl, result⟩, ?_⟩
    · cases star <;> rfl
    · rw [log]
      exact tokens

theorem finish_spec (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.tokens = s.log.tokens ++ (keyword :: star.toList))
    (bounds : ∀ x, star = some x →
      x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ (specSource src).length)
    (progress : ∀ v stop tr, child = .hit v stop tr → keyword.span.start.val ≤ stop)
    (hp : dispatch.StagePost (NodeValue (specSource src)) t r u child) :
    finish u (savedHead s ctx keyword star) r ⦃ next out => Delivers src depth (fun reply state =>
      dispatch.StagePost (NodeValue (specSource src)) s reply state
        (Full.yieldFinish ctx pos (specToken keyword) (star.map specToken) child)) next out ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := ext.trans more
  unfold finish
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      apply WP.spec_bind (trace.Trace.rollback h grow.2.1 grow.2.2.2)
      rintro log ⟨valid, _, tokens⟩
      rw [WP.spec_ok]
      apply Delivers.done
      exact ⟨⟨grow.1, valid, grow.2.2.1, by simp [tokens]⟩, tokens, by rw [post.2]; rfl⟩
    | Parse e =>
      cases e <;> simp only [operand_pos_eq, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss =>
        rw [post.2]
        cases star <;> rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, stop, tr, hit, ⟨p, rfl, rel⟩, tokens⟩ := post
    rw [hit]
    refine finish_hit h32 grow ?_ bounds (progress v stop tr hit) rel
    rw [tokens, ht]
    cases star <;> simp [markedTrace]

end seedbed_typescript.parser.driver.yield_expression
