import Proofs.Parser.PrimaryAlts
import Proofs.Parser.StarSingle
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def MeansAll (l : View) (ids : List tree.NodeId) (vs : List Spec.Node) : Prop :=
  ∃ K, ∀ K', K ≤ K' → ids.mapM (meaning l K') = some vs

theorem MeansAll.grow {l l' : View} {ids : List tree.NodeId} {vs : List Spec.Node}
    (h : MeansAll l ids vs) (hp : l.Sub l') : MeansAll l' ids vs := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun K' hK' => listMapM_le (fun a => meaning_le_gen hp K K' hK' a) ids vs (hK K (Nat.le_refl _))⟩

theorem MeansAll.nil (l : View) : MeansAll l [] [] := ⟨0, fun _ _ => rfl⟩

theorem MeansAll.single {l : View} {id : tree.NodeId} {v : Spec.Node} (h : Means l id v) :
    MeansAll l [id] [v] := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun K' hK' => ?_⟩
  have h1 := meaning_le_gen (View.Sub.refl l) k K' hK' _ _ hk
  simp only [List.mapM_cons, List.mapM_nil, h1]
  rfl

theorem slice_two (L A K : List tree.NodeId) :
    slice (L ++ A ++ K) L.length A.length = some A ∧
      slice (L ++ A ++ K) (L ++ A).length K.length = some K := by
  constructor
  · simp [slice, List.append_assoc]
  · simp [slice]

theorem call_means (l : View) (id func : tree.NodeId) (a k : tree.NodeList) (range : text.TextRange)
    (fv : Spec.Node) (avs kvs : List Spec.Node) (ids kids : List tree.NodeId)
    (hid : id.val = l.nodes.length) (hf : Means l func fv)
    (ha : slice l.lists a.start.val a.len.val = some ids)
    (hk : slice l.lists k.start.val k.len.val = some kids)
    (hma : MeansAll l ids avs) (hmk : MeansAll l kids kvs) :
    Means (l.push ⟨.Expr (.Call func a k), range⟩) id (.call fv avs kvs (specSpan range)) := by
  obtain ⟨k1, h1⟩ := hf
  obtain ⟨K2, h2⟩ := hma
  obtain ⟨K3, h3⟩ := hmk
  refine ⟨max (max k1 K2) K3 + 1, ?_⟩
  have hs := View.Sub.push l ⟨.Expr (.Call func a k), range⟩
  have e1 : meaning ⟨l.nodes ++ [⟨.Expr (.Call func a k), range⟩], l.lists, l.ops, l.olists, l.ids⟩ (max (max k1 K2) K3)
      func = some fv :=
    meaning_le_gen hs k1 _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) func fv h1
  have e2 : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.Call func a k), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max (max k1 K2) K3)) = some avs :=
    listMapM_le (fun x => meaning_le hs _ x) ids avs
      (h2 _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have e3 : kids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.Call func a k), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max (max k1 K2) K3)) = some kvs :=
    listMapM_le (fun x => meaning_le hs _ x) kids kvs (h3 _ (Nat.le_max_right _ _))
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, e1, ha, hk, Option.bind_some, e2, e3]
  rfl

theorem subscript_means (l : View) (id value slice' : tree.NodeId) (range : text.TextRange)
    (vv sv : Spec.Node) (hid : id.val = l.nodes.length) (hv : Means l value vv) (hs : Means l slice' sv) :
    Means (l.push ⟨.Expr (.Subscript value slice' .Load), range⟩) id (.subscript vv sv .Load (specSpan range)) := by
  obtain ⟨k1, h1⟩ := hv
  obtain ⟨k2, h2⟩ := hs
  refine ⟨max k1 k2 + 1, ?_⟩
  have e1 : meaning ⟨l.nodes ++ [⟨.Expr (.Subscript value slice' .Load), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max k1 k2) value = some vv :=
    meaning_le_gen (View.Sub.push l _) k1 _ (Nat.le_max_left _ _) value vv h1
  have e2 : meaning ⟨l.nodes ++ [⟨.Expr (.Subscript value slice' .Load), range⟩], l.lists, l.ops, l.olists, l.ids⟩
      (max k1 k2) slice' = some sv :=
    meaning_le_gen (View.Sub.push l _) k2 _ (Nat.le_max_right _ _) slice' sv h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, e1, e2]
  rfl

theorem SQ_single_ref (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n [.ref N] acc p =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (tailRes (fun tr => .seq (acc ++ [tr]))) := by
  rw [SQ_ref]
  congr 1
  funext res
  cases res <;> rfl

def addTwo (args kws : Slice tree.NodeId)
    (fin : tree.NodeList → tree.NodeList → Parser →
      Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser))
    (s2 : Parser) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r2, state3) ← action.add_list s2 args
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let (r3, state4) ← action.add_list state3 kws
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val3 => fin val2 val3 state4
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r4, state4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state3)

theorem addTwo_spec (toks : alloc.vec.Vec token.Token) (s2 : Parser) (args kws : Slice tree.NodeId)
    (fin : tree.NodeList → tree.NodeList → Parser →
      Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser))
    (P : core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Parser → Prop)
    (hg : Good toks s2) (hr : Room toks)
    (hfin : ∀ val2 val3 s4, Good toks s4 → Grow s2 s4 → s4.memo = s2.memo →
      viewOf s4 = ⟨(viewOf s2).nodes, (viewOf s2).lists ++ args.val ++ kws.val, (viewOf s2).ops, (viewOf s2).olists, (viewOf s2).ids⟩ →
      val2.start.val = (viewOf s2).lists.length → val2.len.val = args.val.length →
      val3.start.val = ((viewOf s2).lists ++ args.val).length → val3.len.val = kws.val.length →
      fin val2 val3 s4 ⦃ r s' => P r s' ⦄)
    (hbig : ∀ s', Good toks s' → Grow s2 s' → (viewOf s').Big → P (.Err .TooLarge) s') :
    addTwo args kws fin s2 ⦃ r s' => P r s' ⦄ := by
  unfold addTwo
  step with add_list_content toks s2 args hg hr as ⟨r3, s3, d1, d2, dm, de, dc⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      subst_vars
      obtain ⟨rfl, hbig'⟩ := de _ rfl
      exact hbig _ d1 d2 hbig'
  | Continue nl =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨hv3, hs3, hl3⟩ := dc nl rfl
    step with add_list_content toks s3 kws d1 hr as ⟨r4, s4, e1, e2, em, ee, ec⟩
    step as ⟨cf3, hcf3⟩
    cases cf3 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf3
        subst hcf3
        step*
        subst_vars
        obtain ⟨rfl, hbig'⟩ := ee _ rfl
        exact hbig _ e1 (d2.trans e2) hbig'
    | Continue nk =>
      simp only [unbranch] at hcf3
      subst hcf3
      simp only []
      obtain ⟨hv4, hs4, hl4⟩ := ec nk rfl
      refine hfin nl nk s4 e1 (d2.trans e2) (by rw [em, dm]) ?_ hs3 hl3 ?_ hl4
      · rw [hv4, hv3]
      · rw [hs4, hv3]
      
def genTail : Hit tree.NodeId → RuleFn := fun func src s1 pos x => do
  let (r1, state2) ← expression.parse_genexp src s1 func.«end» x
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← parser.no_match tree.NodeId
      ok (r2, state2)
    | some generator =>
      let v ← action.singleton_seq generator.value
      addTwo (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId))
        (fun val2 val3 state4 => action.finish state4 (tree.NodeKind.Expr (tree.Expr.Call
          func.value val2 val3)) pos generator.«end») state2
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

theorem call_with_generator_eq : expression.call_with_generator = seedThen .Primary genTail := by
  funext src s pos x
  unfold expression.call_with_generator seedThen genTail addTwo
  rw [parse_primary_eq]
  rfl

theorem action_call_gen (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) (a b : Spec.Node) :
    (Spec.grammar st).action src toks .primary p q (.alt 1 (.seq [.val (.node a), .val (.node b)])) =
      .node (.call a [b] [] (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.primaryAction]

theorem gen_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hr : Room toks)
    (hG : RuleSpec st toks src .genexp expression.parse_genexp x) :
    TailSpec st toks src seeds pos x [.ref .genexp] genTail f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 1 t) hit) := by
  intro hfq s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  unfold genTail
  step with hG seeds s left.«end» he (hfq .genexp left.«end».val hpq) hg hqlt hml hm hms as
    ⟨r1, s2, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hF : (fun n => SQ st (specSrc src) (specToks toks) n [.ref .genexp] [.val (.node lv)]
      left.«end».val) = fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []
        left.«end».val .genexp).bind (tailRes (fun tr => .seq ([.val (.node lv)] ++ [tr]))) :=
    funext (fun n => SQ_single_ref st _ _ n .genexp _ _)
  have hA := agree_tail (k := fun tr => .seq ([.val (.node lv)] ++ [tr]))
    (Q' := fun t hit => ∃ gv, t = .seq ([.val (.node lv)] ++ [.val (.node gv)]) ∧
      Means (viewOf s2) hit.value gv)
    (agree_of_agrees (agrees_fuel_le st _ _ .genexp _ _ hf _ g6)
      (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s2) hit.value v)
      (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv'⟩ => ⟨v, by rw [htv], hmv'⟩)
  rw [← hF] at hA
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e <;> exact hA
  | Continue val1 =>
    simp only [unbranch] at hcf
    subst hcf
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
    | some gen =>
      simp only []
      obtain ⟨t, hev, gv, htt, hgm⟩ := hA
      step with singleton_seq_content gen.value as ⟨v, hv⟩
      obtain ⟨g31, g32, g33⟩ := g3
      obtain ⟨hs0, hs1, hs2⟩ := g4
      have hargs : (alloc.vec.Vec.deref v).val = [gen.value] := by simpa [alloc.vec.Vec.deref] using hv
      have hkws : (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)).val = [] := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.new]
      refine addTwo_spec toks s2 _ _ _ (fun r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.ref .genexp] [.val (.node lv)] left.«end».val) f
        (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 1 t) hit) s r s')
        g1 hr ?_ ?_
      · intro val2 val3 s4 k1 k2 k3 k4 k5 k6 k7 k8
        have hlt3 : pos.val < gen.«end».val := by scalar_tac
        step with finish_range toks s4 (.Expr (.Call left.value val2 val3)) pos gen.«end» k1 hr hlt3 g32 as
          ⟨r5, s5, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, hlen⟩
        · have hsub : (viewOf s2).Sub (viewOf s4) := k2.2
          have hsl := slice_two (viewOf s2).lists (alloc.vec.Vec.deref v).val
            (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)).val
          have ha : slice (viewOf s4).lists val2.start.val val2.len.val = some [gen.value] := by
            rw [k5, k6, k4, ← hargs]
            exact hsl.1
          have hk : slice (viewOf s4).lists val3.start.val val3.len.val = some [] := by
            rw [k7, k8, k4, hkws]
            have := hsl.2
            rw [hkws] at this
            exact this
          have hcm := call_means (viewOf s4) id left.value val2 val3 ⟨(toks.val[pos.val]).range.start,
            (toks.val[gen.«end».val - 1]).range.«end»⟩ lv [gv] [] [gen.value] []
            hid (hmv.grow (g2.2.trans hsub)) ha hk (MeansAll.single (hgm.grow hsub)) (MeansAll.nil _)
          refine ⟨f1, g2.trans (k2.trans f2), ⟨by scalar_tac, g32, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨by rw [f3, k3]; exact MemoCorrect.grow g5 (hsub.trans f2.2), by rw [f3, k3]; exact g7⟩,
            t, hev, ⟨.call lv [gv] [] (Spec.extra (specToks toks) pos.val gen.«end».val), ?_, ?_⟩⟩
          · rw [htt]
            exact action_call_gen st _ _ _ lv gv
          · rw [extra_range toks pos.val gen.«end».val hpl hel hs0 hs2, hn]
            exact hcm
      · intro s' h1' h2' h3'
        exact ⟨h1', g2.trans h2', trivial, trivial, trivial, h3'⟩

end seedbed_python.parser
