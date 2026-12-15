import Proofs.Parser.AltChain
import Proofs.Parser.SoftKw
import Proofs.Parser.Finish
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem simple_stmt_actions (toks : List Spec.Tok) (p q : Nat) :
    (∀ v, Spec.pythonGrammar.action src toks .simple_stmt p q (.alt 2 (.seq [.val (.node v)])) =
      .node (.expr v (Spec.extra toks p q))) ∧
    (∀ i v, i ≠ 2 → Spec.pythonGrammar.action src toks .simple_stmt p q (.alt i (.seq [.val (.node v)])) = .node v) ∧
    (∀ i v, i ≠ 2 → Spec.pythonGrammar.action src toks .simple_stmt p q
      (.alt i (.seq [.empty, .val (.node v)])) = .node v) := by
  refine ⟨fun v => ?_, fun i v hi => ?_, fun i v hi => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.simpleStmtAction]
  · rcases i with _ | _ | _ | i
    · simp [grammar_action, Spec.spineAction, Spec.simpleStmtAction,
        Spec.passOn]
    · simp [grammar_action, Spec.spineAction, Spec.simpleStmtAction,
        Spec.passOn]
    · exact absurd rfl hi
    · simp [grammar_action, Spec.spineAction, Spec.simpleStmtAction,
        Spec.passOn]
  · simp [grammar_action, Spec.spineAction, Spec.simpleStmtAction,
      Spec.passOn]

theorem guarded_tok_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (k : token.TokenKind) (pos y : Usize) (f : Nat)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (hact : ∀ q v, Spec.pythonGrammar.action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.empty, .val (.node v)])) = .node v)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec toks src N fN y) :
    AltSpec toks src seeds pos (guardFn k fN) y
      (fun n => cx (specSrc src) (specToks toks) pos.val n (.seq [.ahead (.tok k), .ref N])) f
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) :=
  AltSpec.mono toks src seeds pos _ y _ f
    (fun nodes t hit ⟨t', htt, v, htv, hmv⟩ => ⟨v, by rw [htt, htv]; exact hact _ v, hmv⟩)
    (guard_alt toks src seeds pos y k hk fN (.ref N) f (ref_alt toks src seeds N fN pos y f hf hfit he hp hT))

theorem guarded_pred_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (G : Slice U8 → Parser → Usize → Result Bool)
    (e : Spec.Peg Spec.Rule) (pos y : Usize) (f : Nat)
    (hG : ∀ s, Good toks s → G src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx (specSrc src) (specToks toks) pos.val n (.ahead e) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx (specSrc src) (specToks toks) pos.val n (.ahead e) = some .fail) ⦄)
    (hact : ∀ q v, Spec.pythonGrammar.action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.empty, .val (.node v)])) = .node v)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec toks src N fN y) :
    AltSpec toks src seeds pos (guardPFn G fN) y
      (fun n => cx (specSrc src) (specToks toks) pos.val n (.seq [.ahead e, .ref N])) f
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) :=
  AltSpec.mono toks src seeds pos _ y _ f
    (fun nodes t hit ⟨t', htt, v, htv, hmv⟩ => ⟨v, by rw [htt, htv]; exact hact _ v, hmv⟩)
    (guard_pred_alt toks src seeds pos y G e (.ref N) fN f hG
      (ref_alt toks src seeds N fN pos y f hf hfit he hp hT))

end seedbed_python.parser
