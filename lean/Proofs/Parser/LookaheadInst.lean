import Proofs.Parser.KvBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

instance : Hitty Unit where
  bound _ _ _ _ := True
  shift := fun _ _ => trivial
  mean _ v _ := v = Spec.Value.none
  grow := fun h _ => h

abbrev LookaheadSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) : Prop :=
  SpecG st toks src .t_lookahead target.parse_t_lookahead b

def FollowAns (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p fuel : Nat) (nodes : View) :
    core.result.Result Bool error.ParseError → Prop
  | .Ok true => ∃ v q, SpecAns st src toks .t_lookahead p (.matched v q)
  | .Ok false => SpecAns st src toks .t_lookahead p .noMatch
  | .Err (.InvalidSyntax _) => SpecAns st src toks .t_lookahead p .error
  | .Err (.TooDeep _) => Spec.parseRule (Spec.grammar st) src toks fuel .t_lookahead p = none
  | .Err .TooLarge => nodes.Big

theorem followed_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (x : Usize)
    (hL : LookaheadSpec st toks src x) (seeds : Seeds) (s : Parser) (pos : Usize)
    (he : EndsEof toks) (hfit : SeedsFit .t_lookahead seeds pos.val) (hg : Good toks s)
    (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    target.followed_by_lookahead src s pos x ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
      FollowAns st (specSrc src) (specToks toks) pos.val (x.val / 2) (viewOf s') r ∧
      IfOk r (MemoSolid toks s'.memo.val) ⦄ := by
  unfold target.followed_by_lookahead
  step with hL seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, ?_, trivial⟩
      cases err <;> exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      step*
      simp_all [FollowAns, AgreesG]
    | some hit =>
      step*
      obtain ⟨v, hv, -⟩ := g6
      simp_all [FollowAns]
      exact ⟨v, _, hv⟩

end seedbed_python.parser
