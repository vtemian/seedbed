import Proofs.TypeScript.Parser.DriverLoop
import Proofs.TypeScript.Parser.DriverCursorRead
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

variable {src : reader.Input} {s t u : full.Parser} {depth pos : Nat} {ctx : Initial.Context}
  {keyword : token.Token} {star : Option token.Token} {r : Reply} {child : Initial.Reply Full.Node}

private theorem saved_bounds
    (bounds : ∀ x, star = some x →
      x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.spec.bytes.length) :
    ∀ span, (savedHead s ctx keyword star).operand = .Delegate span →
      span.start.val ≤ span.stop.val ∧ span.stop.val ≤ src.spec.bytes.length := by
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

private theorem finish_hit [src.Fresh] {v : Full.Node} {p : cursor.Read} {tr : Initial.Derivation}
    (h32 : U32.max < Usize.max) (grow : full.Extends s u)
    (tokens : trace.view u.log.entries =
      trace.view s.log.entries ++ (markedTrace pos p.stop.val keyword star tr).observed)
    (bounds : ∀ x, star = some x →
      x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.spec.bytes.length)
    (lo : keyword.span.start.val ≤ p.node.span.stop.val)
    (rel : p.Valid src.spec pos u v p.stop.val) :
    (do let (next, out) ← wrap u (savedHead s ctx keyword star) p.node
        let k ← cursor.carry next p.stop
        ok (k, out)) ⦃ next out => Delivers src depth (fun reply state =>
      dispatch.StagePost (dispatch.CursorValue src.spec pos) s reply state
        (Full.yieldFinish ctx pos (specToken keyword) (star.map specToken)
          (.hit v p.stop.val tr))) next out ⦄ := by
  apply WP.spec_bind (wrap_spec (savedHead s ctx keyword star) ctx grow.2.1 h32 rfl
    rel.node_rel lo (saved_bounds bounds))
  rintro ⟨next, out⟩ published
  apply WP.spec_bind (cursor.carry_spec published rel.lo rel.gap rel.bound)
  rintro k ⟨ext, log, (⟨rfl, size⟩ | ⟨item, rfl, result⟩)⟩ <;> rw [WP.spec_ok]
  · exact Delivers.done ⟨grow.trans ext, Or.inl size⟩
  · apply Delivers.done
    refine ⟨grow.trans ext, wrapped ctx (savedHead s ctx keyword star) v, p.stop.val,
      markedTrace pos p.stop.val keyword star tr, ?_, result, ?_⟩
    · cases star <;> rfl
    · rw [log]
      exact tokens

theorem finish_spec [src.Fresh] {start : Nat} (h : s.log.Valid) (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (ht : t.log.entries = s.log.entries ++ (keyword :: star.toList).map trace.blank)
    (bounds : ∀ x, star = some x →
      x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.spec.bytes.length)
    (lo : keyword.span.start.val ≤ start) (lower : pos ≤ start)
    (progress : ∀ v stop tr, child = .hit v stop tr → start ≤ stop)
    (hp : dispatch.StagePost (dispatch.CursorValue src.spec start) t r u child) :
    finish u (savedHead s ctx keyword star) r ⦃ next out => Delivers src depth (fun reply state =>
      dispatch.StagePost (dispatch.CursorValue src.spec pos) s reply state
        (Full.yieldFinish ctx pos (specToken keyword) (star.map specToken) child)) next out ⦄ := by
  obtain ⟨more, post⟩ := hp
  have grow := ext.trans more
  unfold finish
  cases r with
  | Err err =>
    cases err with
    | Pending d =>
      apply WP.spec_bind (trace.Trace.rollback_entries h grow.2.1 grow.2.2.2)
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
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
    obtain ⟨p, unpacked, valid⟩ := cursor.unpack_spec rel (progress v stop tr hit)
    rw [hit, valid.end_eq]
    simp only [unpacked, Std.bind_ok]
    refine finish_hit (p := p) (v := v) (tr := tr) h32 grow ?_ bounds (lo.trans valid.lo)
      ⟨rfl, valid.node_rel, lower.trans valid.lo, valid.gap, valid.bound⟩
    rw [tokens, ht]
    cases star <;> simp [markedTrace]

end seedbed_typescript.parser.driver.yield_expression
