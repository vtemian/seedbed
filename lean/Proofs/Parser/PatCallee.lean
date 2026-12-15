import Proofs.Parser.PatStage
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def NodeMv (n : tree.NodeId) (v : Spec.Value) (l : View) : Prop := ∃ n', v = .node n' ∧ Means l n n'

def ListMv (ns : alloc.vec.Vec tree.NodeId) (v : Spec.Value) (l : View) : Prop :=
  ∃ vs, v = .nodes vs ∧ MeansAll l ns.val vs

theorem agreesM_rule (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (q f : Nat) (nodes : View)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (h : Agrees st src toks N q f nodes r) : AgreesM NodeMv st src toks N q f nodes r := by
  cases r with
  | Ok o =>
    cases o with
    | none => exact h
    | some hit =>
      obtain ⟨v, h1, h2⟩ := h
      exact ⟨.node v, h1, v, rfl, h2⟩
  | Err e => cases e <;> exact h

theorem agreesM_list (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (q f : Nat) (nodes : View)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (h : AgreesL st src toks N q f nodes r) : AgreesM ListMv st src toks N q f nodes r := by
  cases r with
  | Ok o =>
    cases o with
    | none => exact h
    | some hit =>
      obtain ⟨vs, h1, h2⟩ := h
      exact ⟨.nodes vs, h1, vs, rfl, h2⟩
  | Err e => cases e <;> exact h

theorem agreesM_g {T : Type} [Hitty T] (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (N : Spec.Rule) (q f : Nat) (nodes : View)
    (r : core.result.Result (Option (Hit T)) error.ParseError)
    (h : AgreesG st src toks N q f nodes r) : AgreesM Hitty.mean st src toks N q f nodes r := by
  cases r with
  | Ok o =>
    cases o with
    | none => exact h
    | some hit => exact h
  | Err e => cases e <;> exact h

theorem callee_rule (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (fN : RuleFn) (b : Usize) (hC : RuleSpec st toks src N fN b) (seeds : Seeds) (s : Parser)
    (pos : Usize) (he : EndsEof toks) (hfit : SeedsFit N seeds pos.val) (hg : Good toks s)
    (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    fN src s pos b ⦃ r s1 => CalleeOK NodeMv st toks src seeds N pos (b.val / 2) s s1 r ⦄ := by
  refine WP.spec_mono (hC seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
  refine ⟨a1, a2, ?_, IfOk.and a5 a7, agreesM_rule _ _ _ _ _ _ _ _ a6⟩
  intro hit hr
  subst hr
  exact ⟨a3.1, a3.2.1⟩

theorem callee_list (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (fN : ListFn) (b : Usize) (hC : ListSpec st toks src N fN b) (seeds : Seeds) (s : Parser)
    (pos : Usize) (he : EndsEof toks) (hfit : SeedsFit N seeds pos.val) (hg : Good toks s)
    (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    fN src s pos b ⦃ r s1 => CalleeOK ListMv st toks src seeds N pos (b.val / 2) s s1 r ⦄ := by
  refine WP.spec_mono (hC seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
  refine ⟨a1, a2, ?_, IfOk.and a5 a7, agreesM_list _ _ _ _ _ _ _ _ a6⟩
  intro hit hr
  subst hr
  exact ⟨a3.1, a3.2.1⟩

theorem callee_g {T : Type} [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (N : Spec.Rule) (fN : PairFnT T) (b : Usize) (hC : SpecG st toks src N fN b)
    (seeds : Seeds) (s : Parser) (pos : Usize) (he : EndsEof toks) (hfit : SeedsFit N seeds pos.val)
    (hg : Good toks s) (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    fN src s pos b ⦃ r s1 => CalleeOK Hitty.mean st toks src seeds N pos (b.val / 2) s s1 r ⦄ := by
  refine WP.spec_mono (hC seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
  refine ⟨a1, a2, ?_, IfOk.and a5 a7, agreesM_g _ _ _ _ _ _ _ _ a6⟩
  intro hit hr
  subst hr
  exact ⟨a3.1, a3.2.1⟩

end seedbed_python.parser
