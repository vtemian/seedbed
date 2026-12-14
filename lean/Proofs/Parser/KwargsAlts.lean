import Proofs.Parser.KwGather3
import Proofs.Parser.KvBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev ArgsT := alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId

instance : Hitty ArgsT where
  bound t n p e := ((∀ i ∈ t.1.val, i.val < n) ∧ ∀ i ∈ t.2.val, i.val < n) ∧
    t.1.val.length + t.2.val.length + p ≤ e + 1
  shift := fun h hp => ⟨h.1, Nat.le_trans (Nat.add_le_add_left hp _) h.2⟩
  mean t v l := ∃ xs ks, v = .args xs ks ∧ MeansAll l t.1.val xs ∧ MeansAll l t.2.val ks
  grow := fun ⟨xs, ks, hv, h1, h2⟩ hs => ⟨xs, ks, hv, h1.grow hs, h2.grow hs⟩

abbrev kwG1 : Spec.Peg Spec.Rule := .gather (.tok .Comma) (.ref .kwarg_or_starred)

abbrev kwG2 : Spec.Peg Spec.Rule := .gather (.tok .Comma) (.ref .kwarg_or_double_starred)

abbrev kwargsAlt0 : Spec.Peg Spec.Rule := .seq [kwG1, .tok .Comma, kwG2]

abbrev kwargsAlt1 : Spec.Peg Spec.Rule := .seq [kwG1]

abbrev kwargsAlt2 : Spec.Peg Spec.Rule := .seq [kwG2]

theorem kwargs_body (st : Spec.Stubs) : (Spec.grammar st).body .kwargs =
    .choice ([kwargsAlt0, kwargsAlt1] ++ [kwargsAlt2]) := rfl

theorem kwargs_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .kwargs = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem kwargs_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    (∀ a x b, (Spec.grammar st).action src toks .kwargs p q (.alt 0 (.seq [.list a, .tok x, .list b])) =
      Spec.keywordArgs (Spec.nodesOf a ++ Spec.nodesOf b)) ∧
    (∀ a, (Spec.grammar st).action src toks .kwargs p q (.alt 1 (.seq [.list a])) =
      Spec.keywordArgs (Spec.nodesOf a)) ∧
    (∀ a, (Spec.grammar st).action src toks .kwargs p q (.alt 2 (.seq [.list a])) =
      Spec.keywordArgs (Spec.nodesOf a)) := by
  refine ⟨fun a x b => ?_, fun a => ?_, fun a => ?_⟩ <;>
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.kwargsAction]

theorem kw_only_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : argument.KeywordItem) (g : RuleFn) (N : Spec.Rule)
    (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (pos : Usize) (he : EndsEof toks)
    (hfit : SeedsFit N seeds pos.val) (hp : pos.val < toks.val.length)
    (hadv : Spec.Rule.advances N = true)
    (hg : ∀ src s pos x, argument.keyword_item src s pos x which = g src s pos x)
    (hS : RuleSpec st toks src N g y)
    (hshape : ∀ m p q v, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (m + 1) [] p N =
      some (.ok (.val (.node v)) q) →
      (Spec.kindAt (specToks toks) p = some .Star ∧ Spec.isStarred v = true) ∨
        (Spec.kindAt (specToks toks) p ≠ some .Star ∧ Spec.isKeyword v = true))
    (i : Nat)
    (hact : ∀ q a, (Spec.grammar st).action (specSrc src) (specToks toks) .kwargs pos.val q (.alt i (.seq [.list a])) =
      Spec.keywordArgs (Spec.nodesOf a)) :
    AltSpecG st toks src seeds pos (fun src s pos x => argument.keywords_only src s pos x which) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.gather (.tok .Comma) (.ref N)])) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .kwargs pos.val nodes (.alt i t) hit) := by
  intro s hgd hml hm hms
  unfold argument.keywords_only
  step with kw_gather_step st toks src seeds hr which g N y f hf pos he hfit hp hadv hg hS hshape s hgd hml hm
    hms as ⟨r1, s1, g1, g2, g3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact g3 [] []
      | TooDeep o => exact g3 [] []
      | TooLarge => exact g3
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      obtain ⟨m1, m2, m3⟩ := g3
      exact ⟨g1, g2, trivial, trivial, ⟨m1, m2⟩, m3 [] []⟩
    | some hit =>
      simp only []
      obtain ⟨p1, p2, p3, p4, p5, p6, pl, L, hA, hB, hK, hbd⟩ := g3
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (some _)›
      refine ⟨g1, g2, ⟨by scalar_tac, p2, ⟨?_, ?_⟩, ?_⟩, p4, ⟨p5, p6⟩, ?_⟩
      · intro id hid
        exact hbd id (List.mem_append_left _ hid)
      · intro id hid
        exact hbd id (List.mem_append_right _ hid)
      · simpa using pl
      · refine ⟨.seq [.list L], hA [] [] _ (eventually_const (fun n => rfl)), _, hact _ L, ?_⟩
        exact ⟨_, _, rfl, hK.1, hK.2⟩

end seedbed_python.parser
