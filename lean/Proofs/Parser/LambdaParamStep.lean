import Proofs.Parser.TokenAlt
import Proofs.Parser.PassStmt
import Proofs.Parser.AtomActions
import Proofs.Parser.LambdaBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem arg_means (l : View) (id : tree.NodeId) (arg : text.TextRange) (range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Arg ⟨arg, none, none⟩, range⟩) id (.arg none (specSpan range)) := by
  refine ⟨1, ?_⟩
  simp [meaning, View.push, hid]

def addArgProd : ProdFn := fun _ s pos => action.add_arg s pos

theorem add_arg_prod : ∀ toks, ProdSpec toks (fun sp => .arg none sp) addArgProd := by
  intro toks hr src s pos hp hg
  unfold addArgProd action.add_arg
  have ht := hg.1
  have hpl : pos.val < s.tokens.val.length := by rw [ht]; exact hp
  step as ⟨i, hi⟩
  step with node_range_exact s pos i hpl hi as ⟨nm, hnm⟩
  step with finish_range toks s (.Arg ⟨nm, none, none⟩) pos i hg hr (by scalar_tac) (by scalar_tac) as
    ⟨r, s', f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1, h2, hv⟩
  · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hlen⟩⟩
  · refine ⟨f1, f2, f3, Or.inr ⟨id, i, rfl, hi, ?_, ?_⟩⟩
    · rw [viewOf_nodes hv]
      simp [hid]
    · have hpi : i.val - 1 = pos.val := by scalar_tac
      have hrng : (⟨(toks.val[pos.val]).range.start, (toks.val[i.val - 1]).range.«end»⟩ : text.TextRange) =
          (toks.val[pos.val]).range := by
        simp only [hpi]
      rw [hrng] at hv
      rw [hv]
      exact arg_means (viewOf s) id nm _ hid

def paramBody : RuleFn := tokElse .Name addArgProd noMatchFn

theorem parse_lambda_param_eq : lambda.parse_lambda_param = viaDescend paramBody := by
  funext src s pos x
  unfold lambda.parse_lambda_param viaDescend paramBody tokElse noMatchFn addArgProd
  rfl

theorem lambda_param_body (st : Spec.Stubs) : (Spec.grammar st).body .lambda_param =
    .choice ([] ++ [.seq [.tok .Name]]) := rfl

theorem lambda_param_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .lambda_param = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem lambda_param_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q k : Nat) :
    (Spec.grammar st).action src toks .lambda_param p q (.alt 0 (.seq [.tok k])) =
      .node (.arg none (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.lambdaParamAction]

theorem lambda_param_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec st toks src .lambda_param paramBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold paramBody
  refine raw_of_alt st toks src seeds .lambda_param _ x pos s _ (fun n => ?_) hg hml hm hms
    (tok_else_spec st toks src seeds pos x .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      (by simp [Spec.isLayoutKind]) _ _ _ (fun _ => some .fail) _ 0 _ hr hp
      (fun nodes hit he' hk hm' => ?_) (add_arg_prod toks) (noMatch_alt st toks src seeds pos x _ _))
  · rw [chain_run st _ _ .lambda_param pos.val [] (.seq [.tok .Name]) (lambda_param_not_leftRec st)
      (lambda_param_body st) n]
    rfl
  · refine ⟨.arg none (specSpan (toks.val[pos.val]).range), ?_, hm'⟩
    rw [he', lambda_param_action, extra_tok toks pos.val hp (by simp [hk, Spec.isLayoutKind])]

theorem parse_lambda_param_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) : RuleSpec st toks src .lambda_param lambda.parse_lambda_param b := by
  rw [parse_lambda_param_eq]
  exact desc_rule_step st toks src .lambda_param paramBody b (fun c _ => lambda_param_raw_step st toks src hr c)

end seedbed_python.parser
