import Proofs.Parser.TokenAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def passBody : RuleFn := tokElse .KwPass (finishProd (.Stmt .Pass)) noMatchFn

theorem parse_pass_stmt_eq : statement.parse_pass_stmt = viaDescend passBody := by
  funext src s pos x
  unfold statement.parse_pass_stmt viaDescend passBody tokElse noMatchFn finishProd
  rfl

theorem pass_body : Spec.pythonGrammar.body .pass_stmt =
    .choice ([] ++ [.seq [.tok .KwPass]]) := rfl

theorem pass_not_leftRec : Spec.pythonGrammar.leftRec .pass_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem pass_action (toks : List Spec.Tok) (p q k : Nat) :
    Spec.pythonGrammar.action src toks .pass_stmt p q (.alt 0 (.seq [.tok k])) = .node (.pass (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.spineAction, Spec.passAction]

theorem pass_means_prod (l : View) (id : tree.NodeId) (range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Stmt .Pass, range⟩) id (.pass (specSpan range)) := pass_means l _ id range hid rfl

theorem pass_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec toks src .pass_stmt passBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold passBody
  refine raw_of_alt toks src seeds .pass_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (tok_else_spec toks src seeds pos x .KwPass (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (by simp [Spec.isLayoutKind]) _ _ _ (fun _ => some .fail) _ 0 _ hr hp
      (fun nodes hit he' hk hm' => ?_) (finish_prod toks _ _ (fun l id range hid => pass_means_prod l id range hid))
      (noMatch_alt toks src seeds pos x _ _))
  · rw [chain_run _ _ .pass_stmt pos.val [] (.seq [.tok .KwPass]) (pass_not_leftRec) (pass_body) n]
    rfl
  · refine ⟨.pass (specSpan (toks.val[pos.val]).range), ?_, hm'⟩
    rw [he', pass_action, extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])]

theorem parse_pass_stmt_rule_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) : RuleSpec toks src .pass_stmt statement.parse_pass_stmt b := by
  rw [parse_pass_stmt_eq]
  exact desc_rule_step toks src .pass_stmt passBody b (fun c _ => pass_raw_step toks src hr c)

end seedbed_python.parser
