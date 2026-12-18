import Proofs.Parser.StarExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starTupleAlt : Spec.Peg Spec.Rule :=
  .seq [.ref .star_expression, .plus (preAlt .Comma .star_expression), .opt (.tok .Comma)]

def starSingleAlt : Spec.Peg Spec.Rule := .seq [.ref .star_expression, .tok .Comma]

def starChain (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p n : Nat) :=
  chainTo [cx (specSrc src) (specToks toks) p n starTupleAlt,
      cx (specSrc src) (specToks toks) p n starSingleAlt] 0
    (cx (specSrc src) (specToks toks) p n (passAlt .star_expression))

theorem singleton_seq_content (node : tree.NodeId) :
    action.singleton_seq node ⦃ v => v.val = [node] ⦄ := by
  unfold action.singleton_seq
  step*

theorem star_expressions_actions (toks : List Spec.Tok) (p : Nat) :
    (∀ q a items o, Spec.pythonGrammar.action src toks .star_expressions p q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Load (Spec.extra toks p q))) ∧
    (∀ q a j, Spec.pythonGrammar.action src toks .star_expressions p q
      (.alt 1 (.seq [.val (.node a), .tok j])) = .node (.tuple [a] .Load (Spec.extra toks p q))) ∧
    (∀ q v, Spec.pythonGrammar.action src toks .star_expressions p q (.alt 2 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun q a items o => ?_, fun q a j => ?_, fun q v => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.starExpressionsAction]
  · simp [grammar_action, Spec.spineAction, Spec.starExpressionsAction]
  · simp [grammar_action, Spec.spineAction, Spec.starExpressionsAction,
      Spec.passOn]

theorem star_chain_fail (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p : Nat)
    (h : SpecAns (specSrc src) (specToks toks) .star_expression p .noMatch) :
    Eventually (starChain src toks p) .fail := by
  obtain ⟨m, hm⟩ := ev_run h
  refine ⟨m, fun n hn => ?_⟩
  simp only [starChain, chainTo, starTupleAlt, starSingleAlt, passAlt, cx_seq, SQ_ref,
    hm n hn, resOf, Option.bind_some, kont, chooseNext]

theorem star_chain_pass (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p q : Nat) (a : Spec.Node)
    (h : SpecAns (specSrc src) (specToks toks) .star_expression p (.matched (.node a) q))
    (hk : Spec.kindAt (specToks toks) q ≠ some .Comma) :
    ∃ t, Eventually (starChain src toks p) (.ok t q) ∧
      Spec.pythonGrammar.action (specSrc src) (specToks toks) .star_expressions p q t = .node a := by
  have hev := ev_run h
  have h0 : Eventually (fun n => cx (specSrc src) (specToks toks) p n starTupleAlt) .fail :=
    lift_ref_ev _ _ _ _ _ _ _ _ hev (plusR_fail src toks .Comma .star_expression _ _ _ q
      (iterAns_fail (StepF src toks .Comma .star_expression)
        (eventually_const (fun n => preAlt_no (specSrc src) (specToks toks) q n .Comma .star_expression hk))))
  have h1 : Eventually (fun n => cx (specSrc src) (specToks toks) p n starSingleAlt) .fail :=
    lift_ref_no _ _ _ _ _ _ _ _ _ hev hk
  refine ⟨.alt 2 (.seq [.val (.node a)]), ?_, (star_expressions_actions _ p).2.2 q a⟩
  unfold starChain
  simp only [chainTo, passX]
  refine eventually_bind h0 ?_
  simp only [chooseNext]
  refine eventually_bind h1 ?_
  obtain ⟨m, hm⟩ := hev
  refine ⟨m, fun n hn => ?_⟩
  simp only [hm n hn]
  rfl

theorem star_chain_tuple (src : Slice U8) (toks : alloc.vec.Vec token.Token) (p q e e2 : Nat)
    (a : Spec.Node) (acc : List (Spec.PTree Spec.Value))
    (h : SpecAns (specSrc src) (specToks toks) .star_expression p (.matched (.node a) q))
    (hk : Spec.kindAt (specToks toks) q = some .Comma)
    (hi : IterAns (StepF src toks .Comma .star_expression) toks.val.length [] q (.ok (.list acc) e))
    (ho : (Spec.kindAt (specToks toks) e = some .Comma ∧ e2 = e + 1) ∨
      (Spec.kindAt (specToks toks) e ≠ some .Comma ∧ e2 = e)) :
    ∃ t, Eventually (starChain src toks p) (.ok t e2) ∧
      Spec.pythonGrammar.action (specSrc src) (specToks toks) .star_expressions p e2 t =
        .node (.tuple (a :: Spec.seconds acc) .Load (Spec.extra (specToks toks) p e2)) := by
  have hev := ev_run h
  cases acc with
  | nil =>
    have he := iterAns_nil_end src toks .Comma .star_expression q e hi
    subst e
    have he2 : e2 = q + 1 := ho.elim And.right (fun h => absurd hk h.1)
    subst e2
    have h0 : Eventually (fun n => cx (specSrc src) (specToks toks) p n starTupleAlt) .fail :=
      lift_ref_ev _ _ _ _ _ _ _ _ hev (plusR_fail src toks .Comma .star_expression _ _ _ _ hi)
    have h1 : Eventually (fun n => cx (specSrc src) (specToks toks) p n starSingleAlt)
        (.ok (.seq [.val (.node a), .tok q]) (q + 1)) :=
      lift_ref_tok_ev _ _ _ _ _ _ _ _ _ hev hk (eventually_const (fun _ => rfl))
    refine ⟨.alt 1 (.seq [.val (.node a), .tok q]), ?_, (star_expressions_actions _ p).2.1 _ a q⟩
    unfold starChain
    simp only [chainTo]
    refine eventually_bind h0 ?_
    simp only [chooseNext]
    exact eventually_bind h1 (eventually_const (fun _ => rfl))
  | cons t ts =>
    obtain ⟨o, hoe⟩ := opt_comma_ev (specSrc src) (specToks toks) [.val (.node a), .list (t :: ts)] e e2 ho
    have h0 : Eventually (fun n => cx (specSrc src) (specToks toks) p n starTupleAlt)
        (.ok (.seq [.val (.node a), .list (t :: ts), .opt o]) e2) :=
      lift_ref_ev _ _ _ _ _ _ _ _ hev (plusR_ok src toks .Comma .star_expression _ _ _ _ _ _ hi hoe)
    refine ⟨.alt 0 (.seq [.val (.node a), .list (t :: ts), .opt o]), ?_,
      (star_expressions_actions _ p).1 _ a _ o⟩
    unfold starChain
    simp only [chainTo]
    exact eventually_bind h0 (eventually_const (fun _ => rfl))

end seedbed_python.parser
