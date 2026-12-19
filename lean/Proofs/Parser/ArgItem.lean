import Proofs.Parser.ArgGather
import Proofs.Parser.KeywordArgument
import Proofs.Parser.NamedExpression
import Proofs.Parser.SlicesRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem nf_eq_gen (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (e : Spec.Peg Spec.Rule) (k : token.TokenKind) (hc : e.isCut = false) :
    cx src toks p n (.seq [e, .notAhead (.tok k)]) = (cx src toks p n e).bind (nfK toks k) := by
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

theorem not_followed_gen (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (g : RuleFn) (pos y : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q0 : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (hI : AltSpec toks src seeds pos g y F f Q0) :
    AltSpec toks src seeds pos (notFollowedFn k g) y (fun n => (F n).bind (nfK (specToks toks) k)) f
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


def argItemBody : RuleFn := orElse argument.parse_starred_expression (notFollowedFn .Equal namedBody)

def argItemFn : RuleFn := fun src s pos x => do
  let keyword ← argument.keyword_argument s pos x
  if keyword then noMatchFn src s pos x
  else argItemBody src s pos x

theorem argument_item_eq : argument.argument_item = argItemFn := by
  funext src s pos x
  unfold argument.argument_item argItemFn argItemBody noMatchFn orElse notFollowedFn namedBody
    argument.named_or_plain_expression
  rfl

theorem AltSpec.congrF (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) {F F' : Nat → Option (Spec.Res Spec.Value)} (f : Nat)
    {Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (h : ∀ n, F n = F' n)
    (hA : AltSpec toks src seeds pos g x F f Q) : AltSpec toks src seeds pos g x F' f Q := by
  rw [show F' = F from funext (fun n => (h n).symm)]
  exact hA

theorem cx_choice2 (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (A B : Spec.Peg Spec.Rule) :
    cx src toks p n (.choice [A, B]) =
      (cx src toks p n A).bind (chooseNext 0 ((cx src toks p n B).bind (chooseNext 1 (some .fail)))) := by
  simp only [cx, Spec.exec, execChoice_cons, execChoice_nil]

theorem nf_alt_ref (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (pos y : Usize) (f : Nat)
    (hf : f ≤ y.val / 2) (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hT : RuleSpec toks src N fN y) :
    AltSpec toks src seeds pos (notFollowedFn k fN) y
      (fun n => cx (specSrc src) (specToks toks) pos.val n (.seq [.ref N, .notAhead (.tok k)])) f
      (fun nodes t hit => ∃ v, t = .seq [.val (.node v), .empty] ∧ Means nodes hit.value v) := by
  refine AltSpec.congrF toks src seeds pos _ y f (fun n => (nf_eq_gen _ _ pos.val n (.ref N) k rfl).symm)
    (AltSpec.mono toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
      (not_followed_gen toks src seeds fN pos y _ f _ k hk
        (ref_alt toks src seeds N fN pos y f hf hfit he hp hT)))
  obtain ⟨t0, rfl, v, rfl, hm⟩ := h
  exact ⟨v, rfl, hm⟩

def QX (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, (t = .alt 0 (.val (.node v)) ∨ t = .alt 1 (.seq [.val (.node v), .empty])) ∧ Means nodes hit.value v

theorem argX_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfA : SeedsFit .assignment_expression seeds pos.val) (hfE : SeedsFit .expression seeds pos.val)
    (hA : RuleSpec toks src .assignment_expression expression.parse_assignment_expression y)
    (hE : RuleSpec toks src .expression expression.parse_expression y) :
    AltSpec toks src seeds pos namedBody y (fun n => cx (specSrc src) (specToks toks) pos.val n argX) f QX := by
  unfold namedBody
  refine AltSpec.congrF toks src seeds pos _ y f (fun n => (cx_choice2 _ _ pos.val n _ _).symm)
    (orElse_spec toks src seeds pos y _ _ _ _ f 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (.ref .assignment_expression))
      (AltSpec.mono toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
        (ref_alt toks src seeds .assignment_expression _ pos y f hf hfA he hp hA))
      (last_spec toks src seeds pos y _ _ f 1 _
        (AltSpec.mono toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
          (nf_alt_ref toks src seeds .expression _ .ColonEqual kind_colon pos y f hf hfE he hp hE))))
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

theorem KeywordArgument.positional {toks : List Spec.Tok} {p : Nat} (src : List Nat)
    (hn : Spec.kindAt toks p = some .Name) (he : Spec.kindAt toks (p + 1) = some .Equal) :
    Eventually (fun n => cx src toks p n elemA) .fail := by
  obtain ⟨i, hi⟩ := ev_run (PrimaryExpression.keyword_name src hn he)
  refine ⟨i + 1, fun n h => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by scalar_tac)
  have hr := hi (m + 1) (by scalar_tac)
  simp only [cx, argX, Spec.exec, Spec.execChoice, Spec.execSeq, hr]
  simp [resOf, Spec.run_succ, grammar_body, grammar_leftRec,
    Spec.Rule.leftRecursive, Spec.Rule.body, Spec.Body.rule, Spec.Body.starred_expression,
    Spec.Body.assignment_expression, Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor,
    Spec.Peg.isCut, Spec.ruleRes, Spec.notAheadRes, hn, he]

theorem elem_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfT : SeedsFit .starred_expression seeds pos.val)
    (hfA : SeedsFit .assignment_expression seeds pos.val) (hfE : SeedsFit .expression seeds pos.val)
    (hT : RuleSpec toks src .starred_expression argument.parse_starred_expression y)
    (hA : RuleSpec toks src .assignment_expression expression.parse_assignment_expression y)
    (hE : RuleSpec toks src .expression expression.parse_expression y) :
    AltSpec toks src seeds pos argItemFn y (fun n => cx (specSrc src) (specToks toks) pos.val n elemA) f
      SepQA := by
  suffices body : AltSpec toks src seeds pos argItemBody y
      (fun n => cx (specSrc src) (specToks toks) pos.val n elemA) f SepQA by
    intro s hg hml hm hms
    unfold argItemFn
    step with keyword_argument_spec s pos y as ⟨kw, hb⟩
    split
    · obtain ⟨_, hn, heq⟩ := hb (by assumption)
      rw [hg.1] at hn heq
      simp only [noMatchFn, no_match, bind_ok, WP.spec_ok]
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, KeywordArgument.positional _ hn heq⟩
    · exact body s hg hml hm hms
  unfold argItemBody
  refine AltSpec.congrF toks src seeds pos _ y f (fun n => (cx_choice2 _ _ pos.val n _ _).symm)
    (orElse_spec toks src seeds pos y _ _ _ _ f 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (.ref .starred_expression))
      (AltSpec.mono toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
        (ref_alt toks src seeds .starred_expression _ pos y f hf hfT he hp hT))
      (last_spec toks src seeds pos y _ _ f 1 _
        (AltSpec.mono toks src seeds pos _ y _ f (fun nodes t hit h => ?_)
          (AltSpec.congrF toks src seeds pos _ y f (fun n => (nf_eq_gen _ _ pos.val n argX .Equal rfl).symm)
            (not_followed_gen toks src seeds namedBody pos y _ f _ .Equal kind_equal
              (argX_alt toks src seeds pos y f hf he hp hfA hfE hA hE))))))
  · obtain ⟨v, rfl, hm⟩ := h
    exact ⟨v, rfl, hm⟩
  · obtain ⟨t0, rfl, hq⟩ := h
    exact argument_node_of_QX hq

end seedbed_python.parser
