import Proofs.Parser.TypeParamSeq
import Proofs.Parser.HandlerBody
import Proofs.Parser.FstringOpt
import Proofs.Parser.AtomActions
import Proofs.Parser.DefinitionFunctionBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem type_param_means_opts (l : View) (b d : Option tree.NodeId) (bv dv : Option Spec.Node)
    (hb : MeansOpt l b bv) (hd : MeansOpt l d dv) :
    ∃ k, b.mapM (meaning l k) = some bv ∧ d.mapM (meaning l k) = some dv := by
  obtain ⟨k1, h1⟩ := hb
  obtain ⟨k2, h2⟩ := hd
  exact ⟨max k1 k2,
    optionMapM_le (fun a => meaning_le_gen (View.Sub.refl l) k1 (max k1 k2) (by scalar_tac) a) b bv h1,
    optionMapM_le (fun a => meaning_le_gen (View.Sub.refl l) k2 (max k1 k2) (by scalar_tac) a) d dv h2⟩

theorem type_var_means (l : View) (id : tree.NodeId) (nm : text.TextRange) (b d : Option tree.NodeId)
    (bv dv : Option Spec.Node) (range : text.TextRange) (hid : id.val = l.nodes.length)
    (hb : MeansOpt l b bv) (hd : MeansOpt l d dv) :
    Means (l.push ⟨.TypeParam (.TypeVar nm b d), range⟩) id
      (.typeVar (specSpan nm) bv dv (specSpan range)) := by
  obtain ⟨k, h1, h2⟩ := type_param_means_opts l b d bv dv hb hd
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.TypeParam (.TypeVar nm b d), range⟩
  have h1' : b.mapM (meaning ⟨l.nodes ++ [⟨.TypeParam (.TypeVar nm b d), range⟩], l.lists, l.ops,
      l.olists, l.ids⟩ k) = some bv := optionMapM_le (fun a => meaning_le hsub k a) b bv h1
  have h2' : d.mapM (meaning ⟨l.nodes ++ [⟨.TypeParam (.TypeVar nm b d), range⟩], l.lists, l.ops,
      l.olists, l.ids⟩ k) = some dv := optionMapM_le (fun a => meaning_le hsub k a) d dv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h1', h2']
  rfl

theorem type_var_tuple_means (l : View) (id : tree.NodeId) (nm : text.TextRange)
    (d : Option tree.NodeId) (dv : Option Spec.Node) (range : text.TextRange)
    (hid : id.val = l.nodes.length) (hd : MeansOpt l d dv) :
    Means (l.push ⟨.TypeParam (.TypeVarTuple nm d), range⟩) id
      (.typeVarTuple (specSpan nm) dv (specSpan range)) := by
  obtain ⟨k, h2⟩ := hd
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.TypeParam (.TypeVarTuple nm d), range⟩
  have h2' : d.mapM (meaning ⟨l.nodes ++ [⟨.TypeParam (.TypeVarTuple nm d), range⟩], l.lists, l.ops,
      l.olists, l.ids⟩ k) = some dv := optionMapM_le (fun a => meaning_le hsub k a) d dv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h2']
  rfl

theorem param_spec_means (l : View) (id : tree.NodeId) (nm : text.TextRange)
    (d : Option tree.NodeId) (dv : Option Spec.Node) (range : text.TextRange)
    (hid : id.val = l.nodes.length) (hd : MeansOpt l d dv) :
    Means (l.push ⟨.TypeParam (.ParamSpec nm d), range⟩) id
      (.paramSpec (specSpan nm) dv (specSpan range)) := by
  obtain ⟨k, h2⟩ := hd
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.TypeParam (.ParamSpec nm d), range⟩
  have h2' : d.mapM (meaning ⟨l.nodes ++ [⟨.TypeParam (.ParamSpec nm d), range⟩], l.lists, l.ops,
      l.olists, l.ids⟩ k) = some dv := optionMapM_le (fun a => meaning_le hsub k a) d dv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h2']
  rfl

def optCall (g : RuleFn)
    (K : Option (Hit tree.NodeId) → Parser →
      Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser))
    (src : Slice U8) (state : Parser) (pos budget : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r, state1) ← g src state pos budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => K val state1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem optCall_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (N : Spec.Rule) (g : RuleFn) (y : Usize)
    (hC : RuleSpec st toks src N g y)
    (K : Option (Hit tree.NodeId) → Parser →
      Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser))
    (post : core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Parser → Prop)
    (s : Parser) (q : Usize) (he : EndsEof toks) (hfit : SeedsFit N seeds q.val)
    (hg : Good toks s) (hq : q.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (herr : ∀ s1 e, Good toks s1 → Grow s s1 →
      Agrees st (specSrc src) (specToks toks) N q.val (y.val / 2) (viewOf s1) (.Err e) →
      post (.Err e) s1)
    (hK : ∀ val s1, Good toks s1 → Grow s s1 → s1.memo.val.length = toks.val.length →
      HitOk toks q s1 (.Ok val) → Solid toks (.Ok val) →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val →
      Agrees st (specSrc src) (specToks toks) N q.val (y.val / 2) (viewOf s1) (.Ok val) →
      K val s1 ⦃ r s' => post r s' ⦄) :
    optCall g K src s q y ⦃ r s' => post r s' ⦄ := by
  unfold optCall
  step with hC seeds s q he hfit hg hq hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      exact herr s1 e g1 g2 g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    exact hK val s1 g1 g2 (by rw [g2.1]; exact hml) g3 g4 g5 g7 g6

end seedbed_python.parser
