import Proofs.Parser.StarAtomParen
import Proofs.Parser.SeedAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def refThen (fN : RuleFn) (tail : Hit tree.NodeId → RuleFn) : RuleFn := fun src s pos x => do
  let (r, s1) ← fN src s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some left => tail left src s1 pos x
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

def Tail2 (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (rest : List (Spec.Peg Spec.Rule)) (tail : Hit tree.NodeId → RuleFn) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) : Prop :=
  (∀ N q, pos.val < q → SeedsFit N seeds q) → ∀ (s : Parser) (left : Hit tree.NodeId) (lv : Spec.Node),
    Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val → Means (viewOf s) left.value lv → pos.val ≤ left.«end».val →
    left.«end».val ≤ toks.val.length → left.«end».val < toks.val.length →
    left.value.val < s.arena.nodes.val.length →
    Solid toks (.Ok (some left)) →
    tail left src s pos x ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n rest [.val (.node lv)] left.«end».val) f Q s r s' ⦄

theorem ref_then_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (pos x : Usize) (rest : List (Spec.Peg Spec.Rule))
    (tail : Hit tree.NodeId → RuleFn) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hf : f ≤ x.val / 2)
    (hfitN : SeedsFit N seeds pos.val) (hlater : ∀ M q, pos.val < q → SeedsFit M seeds q)
    (hN : RuleSpec st toks src N fN x) (hT : Tail2 st toks src seeds pos x rest tail f Q) :
    AltSpec st toks src seeds pos (refThen fN tail) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq (.ref N :: rest))) f Q := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq (.ref N :: rest))) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (kont st (specSrc src) (specToks toks) n rest []) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold refThen
  step with hN seeds s pos he hfitN hg hp hml hm hms as ⟨r1, s1, h1⟩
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
      exact ⟨g1, g2, trivial, trivial, trivial, ln_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
    | some left =>
      simp only []
      obtain ⟨lv, hsa, hmv⟩ := g6
      have hTail := hT (fun M q hq => hlater M q hq) s1 left lv g1 (by rw [g2.1]; exact hml) g5 g7 hmv
        g3.1 g3.2.1 (lt_of_solid he g4 g3.2.1) g3.2.2 g4
      refine WP.spec_mono hTail ?_
      rintro ⟨r, s2⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      refine ⟨a1, g2.trans a2, ?_, a4, a5, ?_⟩
      · exact a3
      · refine agree_bind (mono_run st _ _ pos.val N) (ev_run hsa) ?_
        simpa [kont, resOf] using a6

end seedbed_python.parser
