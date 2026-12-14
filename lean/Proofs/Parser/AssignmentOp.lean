import Proofs.Parser.AssignmentBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def refKop (g : PairFnT tree.Operator) (src : Slice U8) (s : Parser) (p x : Usize)
    (tail : Hit tree.Operator → Parser → StepOut) : StepOut := do
  let (r, s1) ← g src s p x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some hit => tail hit s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem cc_okv (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule) (p q f : Nat)
    (v : Spec.Value) (K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hsa : SpecAns st src toks N p (.matched v q))
    (h : Agree (fun n => K n (.ok (.val v) q)) f Q L r) :
    Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] p N).bind (K n)) f Q L r :=
  agree_bind (mono_run st _ _ p N) (ev_run hsa) (by simpa only [resOf] using h)

theorem cc_errG (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View)
    (K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)) (hKe : ∀ n, K n .error = some .error)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (e : error.ParseError)
    (a : AgreesG (T := tree.Operator) st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind (K n)) f Q
      nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [resOf, hKe n]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

theorem refKop_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (g : PairFnT tree.Operator) (pos p x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (he : EndsEof toks) (hpl : p.val < toks.val.length) (hfit : SeedsFit Spec.Rule.augassign seeds p.val)
    (hN : SpecG (T := tree.Operator) st toks src Spec.Rule.augassign g x)
    (G : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    (hGf : ∀ n, G n .fail = some .fail) (hGe : ∀ n, G n .error = some .error)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (tail : Hit tree.Operator → Parser → StepOut)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hT : ∀ (s1 : Parser) (hit : Hit tree.Operator), Grow s s1 → Good toks s1 →
      s1.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → p.val < hit.«end».val → hit.«end».val ≤ toks.val.length →
      SolidEnd toks hit.«end».val →
      tail hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => G n (.ok (.val (.op hit.value)) hit.«end».val)) f Q s1 r s' ⦄) :
    refKop g src s p x tail ⦃ r s' => AltPost st toks src seeds pos
      (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p.val .augassign).bind (G n))
      f Q s r s' ⦄ := by
  unfold refKop
  step with hN seeds s p he hfit hg hpl hml hm hms as ⟨r1, s1, h1⟩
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      exact cc_errG st toks src .augassign p.val f (x.val / 2) hf (viewOf s1) G hGe
        (Q := Q (viewOf s1)) err g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, cc_none st _ _ _ _ G hGf g6⟩
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hv⟩ := g6
      have hv' : v = .op hit.value := hv
      subst hv'
      have hlt : p.val < hit.«end».val :=
        specAns_adv st _ _ .augassign p.val _ _ rfl (by simp [specToks]; scalar_tac) hsa
      have hTail := hT s1 hit g2 g1 (by rw [g2.1]; exact hml) g5 g7 hlt g3.2.1 g4
      refine WP.spec_mono hTail ?_
      rintro ⟨r, s2⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, g2.trans a2, a3, a4, a5, cc_okv st _ _ .augassign p.val hit.«end».val f _ G hsa a6⟩

end seedbed_python.parser
