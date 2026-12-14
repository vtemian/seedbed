import Proofs.Parser.Prefix
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem await_means (l : View) (id operand : tree.NodeId) (range : text.TextRange) (v : Spec.Node)
    (hid : id.val = l.nodes.length) (hv : Means l operand v) :
    Means (l.push ⟨.Expr (.Await operand), range⟩) id (.await v (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Expr (.Await operand), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k operand = some v from
    meaning_le (View.Sub.push l _) k operand v hk]
  rfl

def awaitAlt : RuleFn := prefixFn .KwAwait (fun v => .Expr (.Await v)) expression.parse_primary

theorem parse_await_primary_eq :
    expression.parse_await_primary = viaDescend (memoBody .AwaitPrimary) := by
  funext src s pos x
  unfold expression.parse_await_primary viaDescend memoBody
  rfl

theorem awaited_eq : expression.awaited = awaitAlt := by
  funext src s pos x
  unfold expression.awaited awaitAlt prefixFn
  rfl

theorem await_primary_raw_eq :
    expression.await_primary_raw = orElse awaitAlt expression.parse_primary := by
  funext src s pos x
  unfold expression.await_primary_raw orElse
  rw [awaited_eq]
  rfl

theorem await_primary_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .AwaitPrimary = expression.await_primary_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem await_primary_body :
    ∀ st : Spec.Stubs, (Spec.grammar st).body .await_primary =
      .choice ([preAlt .KwAwait .primary] ++ [passAlt .primary]) := fun _ => rfl

theorem await_primary_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .await_primary = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem await_primary_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hP : RuleSpec st toks src .primary expression.parse_primary x) :
    RawSpec st toks src .await_primary expression.await_primary_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [await_primary_raw_eq]
  refine raw_of_alt st toks src seeds .await_primary _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x awaitAlt _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (preAlt .KwAwait .primary))
      (prefix_alt st toks src seeds .await_primary .primary 0 expression.parse_primary .KwAwait _ _ pos x _
        (Or.inr (Or.inr (Or.inl rfl)))
        (fun l id operand range v hid hv => await_means l id operand range v hid hv)
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.awaitPrimaryAction])
        hfit he hr hp (by scalar_tac) hP)
      (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds
        .await_primary .primary 1 _ pos x _
        (fun q v => by simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.awaitPrimaryAction, Spec.passOn])
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hP)))
  rw [chain_run st _ _ .await_primary pos.val [preAlt .KwAwait .primary] (passAlt .primary)
    (await_primary_not_leftRec st) (await_primary_body st) n]
  rfl

theorem parse_await_primary_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .primary expression.parse_primary c) :
    RuleSpec st toks src .await_primary expression.parse_await_primary b := by
  rw [parse_await_primary_eq]
  exact memo_rule_step st toks src .AwaitPrimary expression.await_primary_raw await_primary_dispatch_eq b
    (fun c hc => await_primary_raw_step st toks src hr c (hP c hc))

end seedbed_python.parser
