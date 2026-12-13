import Proofs.Parser.ListStatement
import Proofs.Parser.CmpLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem MeansAll.append {l : View} {ids1 ids2 : List tree.NodeId} {vs1 vs2 : List Spec.Node}
    (h1 : MeansAll l ids1 vs1) (h2 : MeansAll l ids2 vs2) : MeansAll l (ids1 ++ ids2) (vs1 ++ vs2) := by
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  refine ⟨max K1 K2, fun K' hK' => ?_⟩
  have e1 := hK1 K' (by scalar_tac)
  have e2 := hK2 K' (by scalar_tac)
  simp only [List.mapM_append, e1, e2]
  rfl

@[step]
theorem seq_extend_loop_content (more : Slice tree.NodeId) (items : alloc.vec.Vec tree.NodeId)
    (index : Usize) (hi : index.val ≤ more.length)
    (h : items.val.length + (more.length - index.val) ≤ Usize.max) :
    action.seq_extend_loop more items index ⦃ v => v.val = items.val ++ more.val.drop index.val ⦄ := by
  unfold action.seq_extend_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨ni, hni⟩
    step as ⟨items1, hitems1⟩
    step as ⟨index1, hindex1⟩
    step with seq_extend_loop_content more items1 index1 (by scalar_tac) (by simp only [hitems1] at *; scalar_tac) as ⟨v, hv⟩
    simp only [hv, hitems1, List.append_assoc]
    have hlt' : index.val < more.val.length := by scalar_tac
    rw [hindex1, hni, List.drop_eq_getElem_cons hlt']
    rfl
  · rename_i hn
    simp only [WP.spec_ok]
    have : more.val.length ≤ index.val := by scalar_tac
    rw [List.drop_of_length_le this]
    simp
termination_by more.length - index.val
decreasing_by scalar_decr_tac


theorem seq_extend_content (items : alloc.vec.Vec tree.NodeId) (more : Slice tree.NodeId)
    (h : items.val.length + more.length ≤ Usize.max) :
    action.seq_extend items more ⦃ v => v.val = items.val ++ more.val ⦄ := by
  unfold action.seq_extend
  step with seq_extend_loop_content more items 0#usize (by scalar_tac) (by scalar_tac) as ⟨v, hv⟩
  simpa using hv


def StepN (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule) :
    Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] e N

theorem sq_plus_ref1 (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n [.plus (.ref N)] acc q =
      ((Spec.iterate (StepN st src toks N n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (plusK acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor, hl]
  congr 1
  funext res
  cases res <;> simp [plusK]

theorem plusN_fail (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (h : IterAns (StepN st src toks N) toks.val.length [] q (.ok (.list []) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (.ref N)] acc q) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_ref1, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusN_ok (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (a : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks N) toks.val.length [] q (.ok (.list (a :: rest)) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (.ref N)] acc q)
      (.ok (.seq (acc ++ [.list (a :: rest)])) e) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_ref1, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusN_error (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : IterAns (StepN st src toks N) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (.ref N)] acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_ref1, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusN_none (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (acc : List (Spec.PTree Spec.Value)) (q f : Nat)
    (h : IterNone (StepN st src toks N) f [] q) :
    SQ st (specSrc src) (specToks toks) f [.plus (.ref N)] acc q = none := by
  rw [sq_plus_ref1, h (toks.val.length + 1)]
  rfl

inductive CollectsL (vw : View) : List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsL vw [] []
  | cons {ids1 : List tree.NodeId} {vs : List Spec.Node} {ids : List tree.NodeId}
      {acc : List (Spec.PTree Spec.Value)} :
      MeansAll vw ids1 vs → CollectsL vw ids acc →
      CollectsL vw (ids1 ++ ids) (.val (.nodes vs) :: acc)

theorem CollectsL.grow {vw vw' : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsL vw ids acc) (hs : vw.Sub vw') : CollectsL vw' ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (hm.grow hs) ih

theorem CollectsL.nil_of {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsL vw ids acc) (ha : acc = []) : ids = [] := by
  cases h with
  | nil => rfl
  | cons _ _ => simp at ha

theorem CollectsL.meansAll {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : CollectsL vw ids acc) : MeansAll vw ids (Spec.flatten acc) := by
  induction h with
  | nil => exact MeansAll.nil _
  | cons hm _ ih =>
    simp only [Spec.flatten]
    exact hm.append ih

end seedbed_python.parser
