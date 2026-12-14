import Proofs.Parser.AtomProds
import Proofs.Parser.Ahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def stringsGuard (g : RuleFn) : RuleFn := fun src s pos x => do
  let b ← parser.«at» s pos token.TokenKind.String
  if b then g src s pos x
  else
    let b1 ← parser.«at» s pos token.TokenKind.FstringStart
    if b1 then g src s pos x
    else
      let b2 ← parser.«at» s pos token.TokenKind.TstringStart
      if b2 then g src s pos x
      else do
        let r ← no_match tree.NodeId
        ok (r, s)

def stringsAhead : Spec.Peg Spec.Rule :=
  .ahead (.choice [.tok .String, .tok .FstringStart, .tok .TstringStart])

theorem strings_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (g : RuleFn) (X : Spec.Peg Spec.Rule) (f : Nat)
    {Q' : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hX : AltSpec st toks src seeds pos g x (fun n => cx st (specSrc src) (specToks toks) pos.val n X) f Q') :
    AltSpec st toks src seeds pos (stringsGuard g) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [stringsAhead, X])) f
      (fun nodes t hit => ∃ t', t = .seq [.empty, t'] ∧ Q' nodes t' hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  have hyes : (Spec.kindAt (specToks toks) pos.val = some .String ∨
      Spec.kindAt (specToks toks) pos.val = some .FstringStart ∨
      Spec.kindAt (specToks toks) pos.val = some .TstringStart) →
      g src s pos x ⦃ r s' => AltPost st toks src seeds pos
        (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [stringsAhead, X])) f
        (fun nodes t hit => ∃ t', t = .seq [.empty, t'] ∧ Q' nodes t' hit) s r s' ⦄ := by
    intro hP
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [stringsAhead, X])) =
        fun n => (cx st (specSrc src) (specToks toks) pos.val n X).bind
          (tailRes (fun t => .seq [.empty, t])) :=
      funext (fun n => ahead_true st _ _ _ _ pos.val n (by
        rcases hP with h | h | h <;> simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, h]))
    rw [hF]
    exact (AltSpec.tail st toks src seeds pos g x _ f (fun t => .seq [.empty, t])
      (fun nodes t hit h => ⟨t, rfl, h⟩) hX) s hg hml hm hms
  unfold stringsGuard
  step with at_kind_spec s pos .String (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b0, hb0⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hb0.mp hb
    exact hyes (Or.inl (kindAt_of_at toks s pos.val _ ht hlt hk))
  · rename_i hb
    have hk0 := kindAt_of_not_at toks s pos.val .String ht (fun h => hb (hb0.mpr h))
    step with at_kind_spec s pos .FstringStart
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
    split
    · rename_i hb'
      obtain ⟨hlt, hk⟩ := hb1.mp hb'
      exact hyes (Or.inr (Or.inl (kindAt_of_at toks s pos.val _ ht hlt hk)))
    · rename_i hb'
      have hk1 := kindAt_of_not_at toks s pos.val .FstringStart ht (fun h => hb' (hb1.mpr h))
      step with at_kind_spec s pos .TstringStart
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
      split
      · rename_i hb''
        obtain ⟨hlt, hk⟩ := hb2.mp hb''
        exact hyes (Or.inr (Or.inr (kindAt_of_at toks s pos.val _ ht hlt hk)))
      · rename_i hb''
        have hk2 := kindAt_of_not_at toks s pos.val .TstringStart ht (fun h => hb'' (hb2.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n =>
          ahead_false st _ _ _ _ pos.val n (by
            simp [cx, Spec.exec, Spec.execChoice, Spec.aheadRes, hk0, hk1, hk2]))⟩

theorem choice_cx (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (alts : List (Spec.Peg Spec.Rule)) :
    cx st src toks p n (.choice alts) =
      Spec.execChoice src toks (Spec.run (Spec.grammar st) src toks n []) [] alts 0 p := by
  simp [cx, Spec.exec]

theorem atom_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q k : Nat) :
    (Spec.grammar st).action src toks .atom p q (.alt 0 (.seq [.tok k])) = .node (.name .Load (Spec.tokSpan toks k)) ∧
    (Spec.grammar st).action src toks .atom p q (.alt 1 (.seq [.tok k])) = .node (.constant .True (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks .atom p q (.alt 2 (.seq [.tok k])) = .node (.constant .False (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks .atom p q (.alt 3 (.seq [.tok k])) = .node (.constant .None (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks .atom p q (.alt 5 (.seq [.tok k])) =
      .node (.constant .Number (Spec.tokSpan toks k)) ∧
    (Spec.grammar st).action src toks .atom p q (.alt 9 (.seq [.tok k])) =
      .node (.constant .Ellipsis (Spec.extra toks p q)) ∧
    (∀ i, (i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8) → ∀ v,
      (Spec.grammar st).action src toks .atom p q (.alt i (.seq [.empty, .val (.node v)])) = .node v) ∧
    (∀ i, (i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8) → ∀ j v,
      (Spec.grammar st).action src toks .atom p q (.alt i (.seq [.empty, .alt j (.val (.node v))])) = .node v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.atomAction]; done)
      | (intro i hi
         rcases hi with rfl | rfl | rfl | rfl <;>
           simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.atomAction,
             Spec.passOn])

theorem choice_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (k : token.TokenKind) (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (e : Spec.Rule × RuleFn) (l : List (Spec.Rule × RuleFn)) (f : Nat) (hf : f ≤ x.val / 2)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfit : ∀ y ∈ e :: l, SeedsFit y.1 seeds pos.val) (hT : ∀ y ∈ e :: l, RuleSpec st toks src y.1 y.2 x) :
    AltSpec st toks src seeds pos (guardFn k (refChain e l)) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n
        (.seq [.ahead (.tok k), .choice ((e :: l).map (fun y => Spec.Peg.ref y.1))])) f
      (fun nodes t hit => ∃ t', t = .seq [.empty, t'] ∧
        ∃ j v, t' = .alt j (.val (.node v)) ∧ Means nodes hit.value v) := by
  refine guard_alt st toks src seeds pos x k hk _ _ f ?_
  have hE : (fun n => cx st (specSrc src) (specToks toks) pos.val n
      (.choice ((e :: l).map (fun y => Spec.Peg.ref y.1)))) = fun n => Spec.execChoice (specSrc src) (specToks toks)
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
        ((e :: l).map (fun y => Spec.Peg.ref y.1)) 0 pos.val :=
    funext (fun n => choice_cx st _ _ pos.val n _)
  rw [hE]
  exact refChain_spec st toks src seeds pos x f hf he hp l e 0 hfit hT

def atomBody : RuleFn :=
  tokElse .Name nameProd (tokElse .KwTrue (constProd .True) (tokElse .KwFalse (constProd .False)
    (tokElse .KwNone (constProd .None) (orElse (stringsGuard string.parse_strings)
      (tokElse .Number numProd (orElse
        (guardFn .Lpar (refChain (.tuple, expression.parse_tuple)
          [(.group, expression.parse_group), (.genexp, expression.parse_genexp)]))
        (orElse (guardFn .Lsqb (refChain (.list, expression.parse_list)
          [(.listcomp, expression.parse_listcomp)]))
          (orElse (guardFn .Lbrace (refChain (.dict, expression.parse_dict)
            [(.set, expression.parse_set), (.dictcomp, expression.parse_dictcomp),
              (.setcomp, expression.parse_setcomp)]))
            (tokElse .Ellipsis (constProd .Ellipsis) noMatchFn)))))))))

theorem parse_atom_eq : expression.parse_atom = viaDescend atomBody := by
  funext src s pos x
  unfold expression.parse_atom viaDescend atomBody tokElse orElse stringsGuard guardFn refChain
    expression.atom_strings expression.atom_parenthesized expression.atom_bracketed
    expression.atom_braced nameProd constProd numProd noMatchFn
  rfl

end seedbed_python.parser
