import Proofs.Parser.AttrBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agree_kont_none {Fa : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)}
    {Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    (hK : ∀ n, K n .fail = some .fail) (h : Eventually Fa .fail) :
    Agree (fun n => (Fa n).bind (K n)) f Q' L (.Ok none) :=
  eventually_bind h (eventually_const (fun n => hK n))

theorem agree_kont_err {Fa : Nat → Option (Spec.Res Spec.Value)} {f f' : Nat}
    {K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)}
    {Q Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    (hm : Mono Fa) (hf : f ≤ f') (hK : ∀ n, K n .error = some .error) (e : error.ParseError)
    (h : Agree Fa f' Q L (.Err e)) :
    Agree (fun n => (Fa n).bind (K n)) f Q' L (.Err e) := by
  cases e with
  | InvalidSyntax o => exact eventually_bind h (eventually_const (fun n => hK n))
  | TooDeep o =>
    show (Fa f).bind (K f) = none
    have h' : Fa f' = none := h
    cases hFa : Fa f with
    | none => rfl
    | some a =>
      have := hm f f' hf a hFa
      rw [h'] at this
      exact nomatch this
  | TooLarge => exact h

theorem ref_then_seeded_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (b : Spec.Res Spec.Value) (M : Memoized) (N : Spec.Rule) (fN : RuleFn)
    (pos x : Usize) (ks : List token.TokenKind) (tail : Hit tree.NodeId → RuleFn) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hf : f ≤ x.val / 2)
    (hlt : ∀ t q, b = .ok t q → pos.val < q) (hfit : SeedsFit (specRule M) seeds pos.val)
    (hRN : specRule M ≠ N)
    (hN : SeededSpec st toks src M N fN x)
    (hT : Tail2 st toks src (addSeed seeds M pos.val b) pos x (ks.map Spec.Peg.tok) tail f Q) :
    AltSpec st toks src (addSeed seeds M pos.val b) pos (refThen fN tail) x
      (fun n => bx st (specSrc src) (specToks toks) (specRule M) pos.val b n
        (.seq (.ref N :: ks.map Spec.Peg.tok))) f Q := by
  intro s hg hml hm hms
  have hF : (fun n => bx st (specSrc src) (specToks toks) (specRule M) pos.val b n
      (.seq (.ref N :: ks.map Spec.Peg.tok))) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [(specRule M, pos.val, b)] pos.val N).bind
        (kont st (specSrc src) (specToks toks) n (ks.map Spec.Peg.tok) []) :=
    funext (fun n => bx_ref_seeded st (specSrc src) (specToks toks) (specRule M) N pos.val b hRN ks n)
  rw [hF]
  have hmono : Mono (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n
      [(specRule M, pos.val, b)] pos.val N) :=
    fun n m h => Spec.run_le (specSrc src) (specToks toks) (Spec.grammar st) n m h _ pos.val N
  unfold refThen
  step with hN seeds b s pos he hlt hg hp hml hm hms as ⟨r1, s1, g1, g2, g3, g4, g5, g6⟩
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
      exact ⟨g1, g2, trivial, trivial, trivial,
        agree_kont_err (K := fun n => kont st (specSrc src) (specToks toks) n (ks.map Spec.Peg.tok) []) hmono hf (fun n => rfl) _ g6⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, g5, agree_kont_none (K := fun n => kont st (specSrc src) (specToks toks) n (ks.map Spec.Peg.tok) []) (fun n => rfl) g6⟩
    | some left =>
      simp only []
      obtain ⟨hmc, hms'⟩ := g5
      obtain ⟨t, hev, lv, rfl, hmv⟩ := g6
      have hTail := hT (fun M' q hq => SeedsFit.add_later b hfit hq) s1 left lv g1
        (by rw [g2.1]; exact hml) hmc hms' hmv
        g3.1 g3.2.1 (lt_of_solid he g4 g3.2.1) g3.2.2 g4
      refine WP.spec_mono hTail ?_
      rintro ⟨r, s2⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      refine ⟨a1, g2.trans a2, a3, a4, a5, ?_⟩
      refine agree_bind hmono hev ?_
      simpa [kont] using a6

end seedbed_python.parser
