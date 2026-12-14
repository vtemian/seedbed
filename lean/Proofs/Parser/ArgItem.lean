import Proofs.Parser.ArgGather
import Proofs.Parser.NamedExpression
import Proofs.Parser.SlicesRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem nf_eq_gen (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (e : Spec.Peg Spec.Rule) (k : token.TokenKind) (hc : e.isCut = false) :
    cx st src toks p n (.seq [e, .notAhead (.tok k)]) = (cx st src toks p n e).bind (nfK toks k) := by
  simp only [cx, Spec.exec, Spec.execSeq, hc]
  simp only [reduceCtorEq, ↓reduceIte, Bool.false_or]
  congr 1
  funext res
  cases res with
  | ok t q =>
    by_cases hk : Spec.kindAt toks q = some k
    · simp [nfK, hk, Spec.notAheadRes]
    · simp [nfK, hk, Spec.notAheadRes]
  | fail => simp [nfK]
  | cutFail => simp [nfK]
  | error => simp [nfK]

theorem not_followed_gen (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (g : RuleFn) (pos y : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q0 : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (hI : AltSpec st toks src seeds pos g y F f Q0) :
    AltSpec st toks src seeds pos (notFollowedFn k g) y (fun n => (F n).bind (nfK (specToks toks) k)) f
      (fun nodes t hit => ∃ t0, t = .seq [t0, .empty] ∧ Q0 nodes t0 hit) := by
  intro s hg hml hm hms
  unfold notFollowedFn
  step with hI s hg hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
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
      | InvalidSyntax _ => exact eventually_bind g6 (eventually_const (fun _ => rfl))
      | TooDeep o =>
        show ((F f).bind _) = none
        rw [show F f = none from g6]
        rfl
      | TooLarge => exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, g5, eventually_bind g6 (eventually_const (fun _ => rfl))⟩
    | some hit =>
      simp only []
      obtain ⟨t, hev, hq⟩ := g6
      step with at_kind_spec s1 hit.«end» k hk as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 hit.«end».val k g1.1 hlt hkk
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, g5, eventually_bind hev (eventually_const (fun n => by
          simp [nfK, hk']))⟩
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 hit.«end».val k g1.1 (fun h => hb (hbb.mpr h))
        simp only [WP.spec_ok]
        refine ⟨g1, g2, g3, g4, g5, .seq [t, .empty], ?_, ⟨t, rfl, hq⟩⟩
        exact eventually_bind hev (eventually_const (fun n => by simp [nfK, hk']))


def argItemFn : RuleFn := orElse argument.parse_starred_expression (notFollowedFn .Equal namedBody)

theorem argument_item_eq : argument.argument_item = argItemFn := by
  funext src s pos x
  unfold argument.argument_item argItemFn orElse notFollowedFn namedBody argument.named_or_plain_expression
  rfl

theorem AltSpec.congrF (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) {F F' : Nat → Option (Spec.Res Spec.Value)} (f : Nat)
    {Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (h : ∀ n, F n = F' n)
    (hA : AltSpec st toks src seeds pos g x F f Q) : AltSpec st toks src seeds pos g x F' f Q := by
  rw [show F' = F from funext (fun n => (h n).symm)]
  exact hA

theorem cx_choice2 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (A B : Spec.Peg Spec.Rule) :
    cx st src toks p n (.choice [A, B]) =
      (cx st src toks p n A).bind (chooseNext 0 ((cx st src toks p n B).bind (chooseNext 1 (some .fail)))) := by
  simp only [cx, Spec.exec, execChoice_cons, execChoice_nil]

theorem nf_alt_ref (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (pos y : Usize) (f : Nat)
    (hf : f ≤ y.val / 2) (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (notFollowedFn k fN) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ref N, .notAhead (.tok k)])) f
      (fun nodes t hit => ∃ v, t = .seq [.val (.node v), .empty] ∧ Means nodes hit.value v) := by
  refine AltSpec.congrF st toks src seeds pos _ y f (fun n => (nf_eq_gen st _ _ pos.val n (.ref N) k rfl).symm)
    (AltSpec.mono st toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
      (not_followed_gen st toks src seeds fN pos y _ f _ k hk
        (ref_alt st toks src seeds N fN pos y f hf hfit he hp hT)))
  obtain ⟨t0, rfl, v, rfl, hm⟩ := h
  exact ⟨v, rfl, hm⟩

def QX (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, (t = .alt 0 (.val (.node v)) ∨ t = .alt 1 (.seq [.val (.node v), .empty])) ∧ Means nodes hit.value v

theorem argX_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfA : SeedsFit .assignment_expression seeds pos.val) (hfE : SeedsFit .expression seeds pos.val)
    (hA : RuleSpec st toks src .assignment_expression expression.parse_assignment_expression y)
    (hE : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos namedBody y (fun n => cx st (specSrc src) (specToks toks) pos.val n argX) f QX := by
  unfold namedBody
  refine AltSpec.congrF st toks src seeds pos _ y f (fun n => (cx_choice2 st _ _ pos.val n _ _).symm)
    (orElse_spec st toks src seeds pos y _ _ _ _ f 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (.ref .assignment_expression))
      (AltSpec.mono st toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
        (ref_alt st toks src seeds .assignment_expression _ pos y f hf hfA he hp hA))
      (last_spec st toks src seeds pos y _ _ f 1 _
        (AltSpec.mono st toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
          (nf_alt_ref st toks src seeds .expression _ .ColonEqual kind_colon pos y f hf hfE he hp hE))))
  · obtain ⟨v, rfl, hm⟩ := h
    exact ⟨v, Or.inl rfl, hm⟩
  · obtain ⟨v, rfl, hm⟩ := h
    exact ⟨v, Or.inr rfl, hm⟩

theorem argument_node_of_QX {nodes : View} {t : Spec.PTree Spec.Value} {hit : Hit tree.NodeId}
    (h : QX nodes t hit) : ∃ v, Spec.argumentNode (.alt 1 (.seq [t, .empty])) = some v ∧
      Means nodes hit.value v := by
  obtain ⟨v, h1 | h1, hm⟩ := h
  · subst h1
    exact ⟨v, rfl, hm⟩
  · subst h1
    exact ⟨v, rfl, hm⟩

theorem elem_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfT : SeedsFit .starred_expression seeds pos.val)
    (hfA : SeedsFit .assignment_expression seeds pos.val) (hfE : SeedsFit .expression seeds pos.val)
    (hT : RuleSpec st toks src .starred_expression argument.parse_starred_expression y)
    (hA : RuleSpec st toks src .assignment_expression expression.parse_assignment_expression y)
    (hE : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos argItemFn y (fun n => cx st (specSrc src) (specToks toks) pos.val n elemA) f
      SepQA := by
  unfold argItemFn
  refine AltSpec.congrF st toks src seeds pos _ y f (fun n => (cx_choice2 st _ _ pos.val n _ _).symm)
    (orElse_spec st toks src seeds pos y _ _ _ _ f 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (.ref .starred_expression))
      (AltSpec.mono st toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
        (ref_alt st toks src seeds .starred_expression _ pos y f hf hfT he hp hT))
      (last_spec st toks src seeds pos y _ _ f 1 _
        (AltSpec.mono st toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
          (AltSpec.congrF st toks src seeds pos _ y f (fun n => (nf_eq_gen st _ _ pos.val n argX .Equal rfl).symm)
            (not_followed_gen st toks src seeds namedBody pos y _ f _ .Equal kind_equal
              (argX_alt st toks src seeds pos y f hf he hp hfA hfE hA hE))))))
  · obtain ⟨v, rfl, hm⟩ := h
    exact ⟨v, rfl, hm⟩
  · obtain ⟨t0, rfl, hq⟩ := h
    exact argument_node_of_QX hq

end seedbed_python.parser
