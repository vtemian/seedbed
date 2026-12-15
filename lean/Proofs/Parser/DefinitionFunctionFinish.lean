import Proofs.Parser.DefinitionFinish
import Proofs.Parser.LambdaEmptyArgs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def OptMeans (l : View) (o : Option tree.NodeId) (v : Option Spec.Node) : Prop :=
  ∃ K, ∀ K', K ≤ K' → o.mapM (meaning l K') = some v

theorem OptMeans.grow {l l' : View} {o : Option tree.NodeId} {v : Option Spec.Node}
    (h : OptMeans l o v) (hp : l.Sub l') : OptMeans l' o v := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun K' hK' => optionMapM_le (fun a => meaning_le_gen hp K K' hK' a) o v (hK K (Nat.le_refl _))⟩

theorem OptMeans.none (l : View) : OptMeans l none none := ⟨0, fun _ _ => rfl⟩

theorem function_means (l : View) (id : tree.NodeId) (nm range : text.TextRange) (isA : Bool)
    (args : tree.NodeId) (returns : Option tree.NodeId) (bl dl tl : tree.NodeList)
    (av : Spec.Node) (rv : Option Spec.Node) (bv dv tv : List Spec.Node)
    (hid : id.val = l.nodes.length) (ha : Means l args av) (hr : OptMeans l returns rv)
    (h1 : ManyOk l bl bv) (h2 : ManyOk l dl dv) (h3 : ManyOk l tl tv) :
    Means (l.push ⟨.Stmt (if isA then .AsyncFunctionDef nm args bl dl returns none tl
        else .FunctionDef nm args bl dl returns none tl), range⟩) id
      (if isA then .asyncFunctionDef (specSpan nm) av bv dv rv tv (specSpan range)
        else .functionDef (specSpan nm) av bv dv rv tv (specSpan range)) := by
  obtain ⟨i1, s1, K1, hK1⟩ := h1
  obtain ⟨i2, s2, K2, hK2⟩ := h2
  obtain ⟨i3, s3, K3, hK3⟩ := h3
  obtain ⟨Ka, hKa⟩ := ha
  obtain ⟨Kr, hKr⟩ := hr
  cases isA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub := View.Sub.push l ⟨.Stmt (.FunctionDef nm args bl dl returns none tl), range⟩
    have m0 := meaning_le_gen hsub Ka (max Ka (max Kr (max K1 (max K2 K3)))) (by scalar_tac) args av hKa
    simp only [View.push] at m0
    have mr : returns.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.FunctionDef nm args bl dl returns none tl), range⟩],
        l.lists, l.ops, l.olists, l.ids⟩ (max Ka (max Kr (max K1 (max K2 K3))))) = some rv :=
      optionMapM_le (fun a => meaning_le hsub _ a) returns rv (hKr _ (by scalar_tac))
    have m1 : i1.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.FunctionDef nm args bl dl returns none tl), range⟩],
        l.lists, l.ops, l.olists, l.ids⟩ (max Ka (max Kr (max K1 (max K2 K3))))) = some bv :=
      listMapM_le (fun a => meaning_le hsub _ a) i1 bv (hK1 _ (by scalar_tac))
    have m2 : i2.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.FunctionDef nm args bl dl returns none tl), range⟩],
        l.lists, l.ops, l.olists, l.ids⟩ (max Ka (max Kr (max K1 (max K2 K3))))) = some dv :=
      listMapM_le (fun a => meaning_le hsub _ a) i2 dv (hK2 _ (by scalar_tac))
    have m3 : i3.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.FunctionDef nm args bl dl returns none tl), range⟩],
        l.lists, l.ops, l.olists, l.ids⟩ (max Ka (max Kr (max K1 (max K2 K3))))) = some tv :=
      listMapM_le (fun a => meaning_le hsub _ a) i3 tv (hK3 _ (by scalar_tac))
    refine ⟨max Ka (max Kr (max K1 (max K2 K3))) + 1, ?_⟩
    rw [meaning]
    simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, s1, s2, s3, Option.bind_some, m0, mr, m1, m2, m3]
    rfl
  · simp only [↓reduceIte]
    have hsub := View.Sub.push l ⟨.Stmt (.AsyncFunctionDef nm args bl dl returns none tl), range⟩
    have m0 := meaning_le_gen hsub Ka (max Ka (max Kr (max K1 (max K2 K3)))) (by scalar_tac) args av hKa
    simp only [View.push] at m0
    have mr : returns.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.AsyncFunctionDef nm args bl dl returns none tl), range⟩],
        l.lists, l.ops, l.olists, l.ids⟩ (max Ka (max Kr (max K1 (max K2 K3))))) = some rv :=
      optionMapM_le (fun a => meaning_le hsub _ a) returns rv (hKr _ (by scalar_tac))
    have m1 : i1.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.AsyncFunctionDef nm args bl dl returns none tl), range⟩],
        l.lists, l.ops, l.olists, l.ids⟩ (max Ka (max Kr (max K1 (max K2 K3))))) = some bv :=
      listMapM_le (fun a => meaning_le hsub _ a) i1 bv (hK1 _ (by scalar_tac))
    have m2 : i2.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.AsyncFunctionDef nm args bl dl returns none tl), range⟩],
        l.lists, l.ops, l.olists, l.ids⟩ (max Ka (max Kr (max K1 (max K2 K3))))) = some dv :=
      listMapM_le (fun a => meaning_le hsub _ a) i2 dv (hK2 _ (by scalar_tac))
    have m3 : i3.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.AsyncFunctionDef nm args bl dl returns none tl), range⟩],
        l.lists, l.ops, l.olists, l.ids⟩ (max Ka (max Kr (max K1 (max K2 K3))))) = some tv :=
      listMapM_le (fun a => meaning_le hsub _ a) i3 tv (hK3 _ (by scalar_tac))
    refine ⟨max Ka (max Kr (max K1 (max K2 K3))) + 1, ?_⟩
    rw [meaning]
    simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, s1, s2, s3, Option.bind_some, m0, mr, m1, m2, m3]
    rfl

def funcStmt (parts : definition.FunctionParts) (args : tree.NodeId) (nl1 nl2 nl3 : tree.NodeList) :
    tree.Stmt :=
  if parts.is_async then .AsyncFunctionDef parts.name args nl1 nl2 parts.returns none nl3
  else .FunctionDef parts.name args nl1 nl2 parts.returns none nl3

def funcAfter (parts : definition.FunctionParts) (decorators : Slice tree.NodeId) (args : tree.NodeId)
    (start e : Usize) (s : Parser) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) :=
  addOne (alloc.vec.Vec.deref parts.body) (fun nl1 s1 =>
    addOne decorators (fun nl2 s2 =>
      addOne (alloc.vec.Vec.deref parts.type_params) (fun nl3 s3 =>
        action.finish_solid s3 (tree.NodeKind.Stmt (funcStmt parts args nl1 nl2 nl3)) start e) s2) s1) s

def emptyThen (fin : tree.NodeId → Parser →
      Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser))
    (state : Parser) (pos : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r, s1) ← action.empty_arguments state pos
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => fin val s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem finish_function_eq (state : Parser) (parts : definition.FunctionParts)
    (decorators : Slice tree.NodeId) (start e empty_at : Usize) :
    definition.finish_function state parts decorators (start, e) empty_at =
      match parts.params with
      | none => emptyThen (fun a s => funcAfter parts decorators a start e s) state empty_at
      | some a => funcAfter parts decorators a start e state := by
  rcases parts with ⟨ia, nm, pr, rt, tp, bd⟩
  cases ia <;> cases pr <;>
    (unfold definition.finish_function emptyThen funcAfter addOne funcStmt
     simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
     first | done | rfl)

theorem func_final_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s3 : Parser)
    (parts : definition.FunctionParts) (args : tree.NodeId) (nl1 nl2 nl3 : tree.NodeList)
    (start e : Usize) (av : Spec.Node) (rv : Option Spec.Node) (bv dv tv : List Spec.Node)
    (hg : Good toks s3) (he : e.val ≤ toks.val.length) (ha : Means (viewOf s3) args av)
    (hret : OptMeans (viewOf s3) parts.returns rv) (m1 : ManyOk (viewOf s3) nl1 bv)
    (m2 : ManyOk (viewOf s3) nl2 dv) (m3 : ManyOk (viewOf s3) nl3 tv) :
    action.finish_solid s3 (tree.NodeKind.Stmt (funcStmt parts args nl1 nl2 nl3)) start e ⦃ r s' =>
      Good toks s' ∧ Grow s3 s' ∧ s'.memo = s3.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (if parts.is_async
          then .asyncFunctionDef (specSpan parts.name) av bv dv rv tv
            (Spec.extra (specToks toks) start.val e.val)
          else .functionDef (specSpan parts.name) av bv dv rv tv
            (Spec.extra (specToks toks) start.val e.val))) ⦄ := by
  step with finish_solid_range toks s3 (.Stmt (funcStmt parts args nl1 nl2 nl3)) start e hg hr as
    ⟨r4, s4, f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, a, c, ha', hc, hv⟩
  · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hbig⟩⟩
  · refine ⟨f1, f2, f3, Or.inr ⟨id, rfl, ?_, ?_⟩⟩
    · have := congrArg (fun v : View => v.nodes.length) hv
      simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at this
      show id.val < s4.arena.nodes.val.length
      rw [hid]
      scalar_tac
    · have hnode : id.val = (viewOf s3).nodes.length := by simpa [viewOf, treeView] using hid
      have := function_means (viewOf s3) id parts.name ⟨a, c⟩ parts.is_async args parts.returns nl1 nl2 nl3
        av rv bv dv tv hnode ha hret m1 m2 m3
      have hsp : specSpan ⟨a, c⟩ = Spec.extra (specToks toks) start.val e.val := by
        rw [extra_eq_solidStop toks start.val e.val he]
        have ht3 : s3.tokens.val = toks.val := by rw [hg.1]
        simp only [ht3] at ha' hc
        simp only [specSpan, ha', hc]
      rw [hsp] at this
      rw [hv]
      unfold funcStmt
      exact this

theorem func_after_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (parts : definition.FunctionParts) (decorators : Slice tree.NodeId) (args : tree.NodeId)
    (start e : Usize) (av : Spec.Node) (rv : Option Spec.Node) (bv dv tv : List Spec.Node)
    (hg : Good toks s1) (he : e.val ≤ toks.val.length) (ha : Means (viewOf s1) args av)
    (hret : OptMeans (viewOf s1) parts.returns rv)
    (hb : MeansAll (viewOf s1) parts.body.val bv) (hd : MeansAll (viewOf s1) decorators.val dv)
    (ht : MeansAll (viewOf s1) parts.type_params.val tv) :
    funcAfter parts decorators args start e s1 ⦃ r s' =>
      Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (if parts.is_async
          then .asyncFunctionDef (specSpan parts.name) av bv dv rv tv
            (Spec.extra (specToks toks) start.val e.val)
          else .functionDef (specSpan parts.name) av bv dv rv tv
            (Spec.extra (specToks toks) start.val e.val))) ⦄ := by
  unfold funcAfter
  refine addOne_spec toks s1 _ bv _ _ hg hr (by simpa [alloc.vec.Vec.deref] using hb)
    (fun nl1 s2 g2 gr2 gm2 mo1 => ?_) (fun s' g gr gm hbg => ⟨g, gr, gm, Or.inl ⟨rfl, hbg⟩⟩)
  refine addOne_spec toks s2 _ dv _ _ g2 hr (hd.grow gr2.2) (fun nl2 s3 g3 gr3 gm3 mo2 => ?_)
    (fun s' g gr gm hbg => ⟨g, gr2.trans gr, by rw [gm, gm2], Or.inl ⟨rfl, hbg⟩⟩)
  refine addOne_spec toks s3 _ tv _ _ g3 hr
    (by simpa [alloc.vec.Vec.deref] using ht.grow (gr2.trans gr3).2)
    (fun nl3 s4 g4 gr4 gm4 mo3 => ?_)
    (fun s' g gr gm hbg => ⟨g, gr2.trans (gr3.trans gr), by rw [gm, gm3, gm2],
      Or.inl ⟨rfl, hbg⟩⟩)
  have hgr : Grow s1 s4 := gr2.trans (gr3.trans gr4)
  refine WP.spec_mono (func_final_spec toks hr s4 parts args nl1 nl2 nl3 start e av rv bv dv tv g4 he
    (ha.grow hgr.2) (hret.grow hgr.2) (mo1.grow (gr3.trans gr4).2) (mo2.grow gr4.2) mo3) ?_
  rintro ⟨r, s'⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨h1, hgr.trans h2, by rw [h3, gm4, gm3, gm2], h4⟩

theorem finish_function_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (parts : definition.FunctionParts) (decorators : Slice tree.NodeId) (start e empty_at : Usize)
    (av : Spec.Node) (rv : Option Spec.Node) (bv dv tv : List Spec.Node)
    (hg : Good toks s1) (he : e.val ≤ toks.val.length) (hel : empty_at.val < toks.val.length)
    (hav1 : ∀ a, parts.params = some a → Means (viewOf s1) a av)
    (hav2 : parts.params = none → av = .arguments [] [] none [] [] none []
      (Spec.extra (specToks toks) empty_at.val empty_at.val))
    (hret : OptMeans (viewOf s1) parts.returns rv)
    (hb : MeansAll (viewOf s1) parts.body.val bv) (hd : MeansAll (viewOf s1) decorators.val dv)
    (ht : MeansAll (viewOf s1) parts.type_params.val tv) :
    definition.finish_function s1 parts decorators (start, e) empty_at ⦃ r s' =>
      Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val < s'.arena.nodes.val.length ∧
        Means (viewOf s') id (if parts.is_async
          then .asyncFunctionDef (specSpan parts.name) av bv dv rv tv
            (Spec.extra (specToks toks) start.val e.val)
          else .functionDef (specSpan parts.name) av bv dv rv tv
            (Spec.extra (specToks toks) start.val e.val))) ⦄ := by
  rw [finish_function_eq]
  rcases hp : parts.params with _ | a
  · simp only []
    have hav := hav2 hp
    unfold emptyThen
    step with empty_arguments_means toks s1 empty_at hg hr hel as ⟨r, s2, g1, g2, g3, g4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e' =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        rcases g4 with ⟨h, hbig⟩ | ⟨id, h, _⟩
        · injection h with h
          subst h
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          exact ⟨g1, g2, g3, Or.inl ⟨rfl, hbig⟩⟩
        · cases h
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      rcases g4 with ⟨h, _⟩ | ⟨id, h, hlt, hm⟩
      · cases h
      · cases h
        refine WP.spec_mono (func_after_spec toks hr s2 parts decorators val start e av rv bv dv tv g1 he
          (by rw [hav]; exact hm) (hret.grow g2.2) (hb.grow g2.2) (hd.grow g2.2) (ht.grow g2.2)) ?_
        rintro ⟨r', s'⟩ ⟨h1, h2, h3, h4⟩
        exact ⟨h1, g2.trans h2, by rw [h3, g3], h4⟩
  · simp only []
    exact func_after_spec toks hr s1 parts decorators a start e av rv bv dv tv hg he (hav1 a hp) hret hb hd ht

end seedbed_python.parser
