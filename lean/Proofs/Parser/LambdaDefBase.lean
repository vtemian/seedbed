import Proofs.Parser.LambdaEmptyArgs
import Proofs.Parser.LambdaParamsStep
import Proofs.Parser.KvDictRule
import Proofs.Parser.Raise
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem lambda_means (l : View) (id a b : tree.NodeId) (range : text.TextRange) (av bv : Spec.Node)
    (hid : id.val = l.nodes.length) (h1 : Means l a av) (h2 : Means l b bv) :
    Means (l.push ⟨.Expr (.Lambda a b), range⟩) id (.lambda av bv (specSpan range)) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  have e1 := meaning_le_gen (View.Sub.refl l) k1 (max k1 k2) (by scalar_tac) _ _ hk1
  have e2 := meaning_le_gen (View.Sub.refl l) k2 (max k1 k2) (by scalar_tac) _ _ hk2
  have hs := View.Sub.push l ⟨.Expr (.Lambda a b), range⟩
  have f1 := meaning_le hs (max k1 k2) a av e1
  have f2 := meaning_le hs (max k1 k2) b bv e2
  refine ⟨max k1 k2 + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  simp only [View.push] at f1 f2
  simp [f1, f2]

def optArg : Option Spec.Node → Spec.PTree Spec.Value
  | none => .opt none
  | some a => .opt (some (.val (.node a)))

def lambdefAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .KwLambda, .opt (.ref .lambda_params), .tok .Colon, .ref .expression]

theorem lambdef_body : Spec.pythonGrammar.body .lambdef = .choice ([] ++ [lambdefAlt]) := rfl

theorem lambdef_not_leftRec : Spec.pythonGrammar.leftRec .lambdef = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem lambdef_action_some (toks : List Spec.Tok) (p q a b : Nat) (av bv : Spec.Node) :
    Spec.pythonGrammar.action src toks .lambdef p q
      (.alt 0 (.seq [.tok a, optArg (some av), .tok b, .val (.node bv)])) =
        .node (.lambda av bv (Spec.extra toks p q)) := by
  simp [optArg, grammar_action, Spec.spineAction, Spec.lambdefAction]

theorem lambdef_action_none (toks : List Spec.Tok) (p q a b : Nat) (bv : Spec.Node) :
    Spec.pythonGrammar.action src toks .lambdef p q
      (.alt 0 (.seq [.tok a, optArg none, .tok b, .val (.node bv)])) =
        .node (.lambda (.arguments [] [] none [] [] none [] (Spec.extra toks (p + 1) (p + 1))) bv
          (Spec.extra toks p q)) := by
  simp [optArg, grammar_action, Spec.spineAction, Spec.lambdefAction]

section
variable (src : List Nat) (toks : List Spec.Tok)

theorem lift_opt_some (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p q : Nat) (t : Spec.PTree Spec.Value) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => Spec.run Spec.pythonGrammar src toks n [] p N) (.ok t q))
    (h : Agree (fun n => SQ src toks n rest (acc ++ [.opt (some t)]) q) f Q L r) :
    Agree (fun n => SQ src toks n (.opt (.ref N) :: rest) acc p) f Q L r := by
  simp only [sq_opt_ref_file]
  exact agree_bind (K := fun n r => optRefK src toks n rest acc p r) (mono_run src toks p N) hev h

theorem lift_opt_none (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => Spec.run Spec.pythonGrammar src toks n [] p N) .fail)
    (h : Agree (fun n => SQ src toks n rest (acc ++ [.opt none]) p) f Q L r) :
    Agree (fun n => SQ src toks n (.opt (.ref N) :: rest) acc p) f Q L r := by
  simp only [sq_opt_ref_file]
  exact agree_bind (K := fun n r => optRefK src toks n rest acc p r) (mono_run src toks p N) hev h

end

theorem lco_errN (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : Agrees (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => SQ (specSrc src) (specToks toks) n (.opt (.ref N) :: rest) acc q) f Q nodes.Big
      (.Err e) := by
  cases e with
  | InvalidSyntax o => exact opt_ref_error _ _ N rest acc q (ev_run a)
  | TooDeep o =>
    exact opt_ref_none _ _ N rest acc q f (run_none_of_parseRule (parseRule_none_le _ _ hf a))
  | TooLarge => exact a

end seedbed_python.parser
