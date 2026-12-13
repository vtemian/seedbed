import Proofs.Parser.Lookahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem execChoice_nil {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → R → Option (Spec.Res V)) (seeds : Spec.Seeds R V) (i p : Nat) :
    Spec.execChoice src toks call seeds [] i p = some .fail := rfl

theorem ref_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos fN y (fun n => cx st (specSrc src) (specToks toks) pos.val n (.ref N)) f
      (fun nodes t hit => ∃ v, t = .val (.node v) ∧ Means nodes hit.value v) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hA := agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ c6)
    (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩)
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA⟩

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem ahead_true (e X : Spec.Peg Spec.Rule) (p n : Nat)
    (hP : cx st src toks p n (.ahead e) = some (.ok .empty p)) :
    cx st src toks p n (.seq [.ahead e, X]) =
      (cx st src toks p n X).bind (tailRes (fun t => .seq [.empty, t])) := by
  have h : Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] (.ahead e) p =
      some (.ok .empty p) := hP
  simp only [cx, Spec.exec, Spec.execSeq] at h ⊢
  rw [h]
  simp only [Option.bind_some, Spec.Peg.isCut, Bool.or_false, List.nil_append]
  congr 1

theorem ahead_false (e X : Spec.Peg Spec.Rule) (p n : Nat)
    (hP : cx st src toks p n (.ahead e) = some .fail) :
    cx st src toks p n (.seq [.ahead e, X]) = some .fail := by
  have h : Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] (.ahead e) p =
      some .fail := hP
  simp only [cx, Spec.exec, Spec.execSeq] at h ⊢
  rw [h]
  rfl

end

theorem AltSpec.tail (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (k : Spec.PTree Spec.Value → Spec.PTree Spec.Value)
    {Q Q' : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hq : ∀ nodes t hit, Q nodes t hit → Q' nodes (k t) hit)
    (h : AltSpec st toks src seeds pos g x F f Q) :
    AltSpec st toks src seeds pos g x (fun n => (F n).bind (tailRes k)) f Q' := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, a5, agree_tail a6 (fun t hit h => hq _ _ _ h)⟩

def guardFn (k : token.TokenKind) (g : RuleFn) : RuleFn := fun src s pos x => do
  let b ← parser.«at» s pos k
  if b then g src s pos x else do
    let r ← no_match tree.NodeId
    ok (r, s)

theorem guard_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (k : token.TokenKind) (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (g : RuleFn) (X : Spec.Peg Spec.Rule) (f : Nat)
    {Q' : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hX : AltSpec st toks src seeds pos g x (fun n => cx st (specSrc src) (specToks toks) pos.val n X) f Q') :
    AltSpec st toks src seeds pos (guardFn k g) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ahead (.tok k), X])) f
      (fun nodes t hit => ∃ t', t = .seq [.empty, t'] ∧ Q' nodes t' hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold guardFn
  step with at_kind_spec s pos k hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val k ht hlt hkk
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ahead (.tok k), X])) =
        fun n => (cx st (specSrc src) (specToks toks) pos.val n X).bind
          (tailRes (fun t => .seq [.empty, t])) :=
      funext (fun n => ahead_true st _ _ _ _ pos.val n (by simp [cx, Spec.exec, Spec.aheadRes, hk']))
    rw [hF]
    exact (AltSpec.tail st toks src seeds pos g x _ f (fun t => .seq [.empty, t])
      (fun nodes t hit h => ⟨t, rfl, h⟩) hX) s hg hml hm hms
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val k ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n =>
      ahead_false st _ _ _ _ pos.val n (by simp [cx, Spec.exec, Spec.aheadRes, hk']))⟩

def refChain : (Spec.Rule × RuleFn) → List (Spec.Rule × RuleFn) → RuleFn
  | e, [] => e.2
  | e, e' :: l => orElse e.2 (refChain e' l)

theorem refChain_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length) :
    ∀ (l : List (Spec.Rule × RuleFn)) (e : Spec.Rule × RuleFn) (i : Nat),
      (∀ y ∈ e :: l, SeedsFit y.1 seeds pos.val) → (∀ y ∈ e :: l, RuleSpec st toks src y.1 y.2 x) →
      AltSpec st toks src seeds pos (refChain e l) x
        (fun n => Spec.execChoice (specSrc src) (specToks toks)
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
          ((e :: l).map (fun y => Spec.Peg.ref y.1)) i pos.val) f
        (fun nodes t hit => ∃ j v, t = .alt j (.val (.node v)) ∧ Means nodes hit.value v) := by
  intro l
  induction l with
  | nil =>
    intro e i hfit hT
    have h0 := ref_alt st toks src seeds e.1 e.2 pos x f hf (hfit e (by simp)) he hp (hT e (by simp))
    have h1 := last_spec st toks src seeds pos x e.2 _ f i
      (fun nodes t hit => ∃ j v, t = .alt j (.val (.node v)) ∧ Means nodes hit.value v)
      (AltSpec.mono st toks src seeds pos _ x _ f (fun nodes t hit h => by
        obtain ⟨v, rfl, hm⟩ := h
        exact ⟨i, v, rfl, hm⟩) h0)
    have hE : (fun n => Spec.execChoice (specSrc src) (specToks toks)
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
        ([e].map (fun y => Spec.Peg.ref y.1)) i pos.val) =
        fun n => (cx st (specSrc src) (specToks toks) pos.val n (.ref e.1)).bind (chooseNext i (some .fail)) :=
      funext (fun n => by simp only [List.map, execChoice_cons, execChoice_nil]; rfl)
    rw [hE]
    exact h1
  | cons e' l ih =>
    intro e i hfit hT
    have h0 := ref_alt st toks src seeds e.1 e.2 pos x f hf (hfit e (by simp)) he hp (hT e (by simp))
    have h1 := orElse_spec st toks src seeds pos x e.2 (refChain e' l) _ _ f i
      (fun nodes t hit => ∃ j v, t = .alt j (.val (.node v)) ∧ Means nodes hit.value v)
      (cx_mono st (specSrc src) (specToks toks) pos.val (.ref e.1))
      (AltSpec.mono st toks src seeds pos _ x _ f (fun nodes t hit h => by
        obtain ⟨v, rfl, hm⟩ := h
        exact ⟨i, v, rfl, hm⟩) h0)
      (ih e' (i + 1) (fun y hy => hfit y (by simp at hy ⊢; tauto)) (fun y hy => hT y (by simp at hy ⊢; tauto)))
    have hE : (fun n => Spec.execChoice (specSrc src) (specToks toks)
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
        ((e :: e' :: l).map (fun y => Spec.Peg.ref y.1)) i pos.val) =
        fun n => (cx st (specSrc src) (specToks toks) pos.val n (.ref e.1)).bind (chooseNext i
          (Spec.execChoice (specSrc src) (specToks toks)
            (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
            ((e' :: l).map (fun y => Spec.Peg.ref y.1)) (i + 1) pos.val)) :=
      funext (fun n => by simp only [List.map, execChoice_cons]; rfl)
    rw [hE]
    exact h1

end seedbed_python.parser
