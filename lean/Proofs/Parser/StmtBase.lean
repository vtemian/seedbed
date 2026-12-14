import Proofs.Parser.BranchFinish
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def AltPostS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ StmtEnd toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val) ∧
    Agree F f (Q (viewOf s')) (viewOf s').Big r

def AltSpecS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) : Prop :=
  ∀ s, Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => AltPostS st toks src seeds pos F f Q s r s' ⦄

def RawSpecS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (g : RuleFn) (x : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit R seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => StmtPost st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄

theorem raw_of_altS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (g : RuleFn) (x pos : Usize) (s : Parser) (C : Nat → Option (Spec.Res Spec.Value))
    (hC : ∀ n, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (n + 1) [] pos.val R =
      (C n).map (Spec.ruleRes (Spec.grammar st) (specSrc src) (specToks toks) R pos.val))
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (h : AltSpecS st toks src seeds pos g x C ((x.val + 1) / 2 - 1)
      (ActQ st (specSrc src) (specToks toks) R pos.val)) :
    g src s pos x ⦃ r s' => StmtPost st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄ := by
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, ifOk_fst a5, agrees_of_chain st _ _ R _ C hC _ _ _ (by scalar_tac) r a6, ifOk_snd a5⟩

theorem last_specS (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (g : RuleFn) (F : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (h : AltSpecS st toks src seeds pos g x F f (fun nodes t hit => Q nodes (.alt i t) hit)) :
    AltSpecS st toks src seeds pos g x (fun n => (F n).bind (chooseNext i (some .fail))) f Q := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, a5, agree_last a6⟩

theorem desc_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (g : RuleFn) (b : Usize) (hg : ∀ c, c.val + 1 = b.val → RawSpecS st toks src R g c) :
    StmtSpec st toks src R (viaDescend g) b := by
  intro seeds s pos he hfit hgd hp hml hm hms
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescend_zero g src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    refine ⟨hgd, Grow.refl _, trivial, trivial, trivial, ?_, trivial⟩
    simp only [Agrees, hb, Nat.zero_div]
    exact parseRule_zero st _ _ _ _
  · refine viaDescend_pos g src s pos b (by scalar_tac) (fun y hy => ?_)
    have hf : (y.val + 1) / 2 = b.val / 2 := by rw [hy]
    have h := hg y hy seeds s pos he hfit hgd hp hml hm hms
    rw [hf] at h
    exact h

end seedbed_python.parser
