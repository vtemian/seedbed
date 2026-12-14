import Proofs.Parser.KwargShape
import Proofs.Parser.Gather4
import Proofs.Parser.PrimaryCalls
import Proofs.Parser.SimpleStmts2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem comma_keyword_item_eq (which : argument.KeywordItem) (fN : RuleFn)
    (hg : ∀ src s pos x, argument.keyword_item src s pos x which = fN src s pos x) :
    ∀ src s pos x, argument.comma_keyword_item src s pos x which = tokThen .Comma fN src s pos x := by
  intro src s pos x
  unfold argument.comma_keyword_item tokThen
  simp only [hg]

theorem MeansAll.cons {l : View} {id : tree.NodeId} {v : Spec.Node} {ids : List tree.NodeId}
    {vs : List Spec.Node} (h1 : Means l id v) (h2 : MeansAll l ids vs) : MeansAll l (id :: ids) (v :: vs) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨max k1 k2, fun K' hK' => ?_⟩
  have e1 := meaning_le_gen (View.Sub.refl l) k1 K' (Nat.le_trans (Nat.le_max_left _ _) hK') _ _ hk1
  simp only [List.mapM_cons, e1, hk2 K' (Nat.le_trans (Nat.le_max_right _ _) hK')]
  rfl

def KSplit (vw : View) (ss ks : List tree.NodeId) (vs : List Spec.Node) : Prop :=
  MeansAll vw ss (vs.filter Spec.isStarred) ∧ MeansAll vw ks (vs.filter Spec.isKeyword)

theorem KSplit.grow {vw vw' : View} {ss ks : List tree.NodeId} {vs : List Spec.Node}
    (h : KSplit vw ss ks vs) (hs : vw.Sub vw') : KSplit vw' ss ks vs :=
  ⟨h.1.grow hs, h.2.grow hs⟩

theorem KSplit.nil (vw : View) : KSplit vw [] [] [] := ⟨MeansAll.nil vw, MeansAll.nil vw⟩

theorem KSplit.star {vw : View} {id : tree.NodeId} {v : Spec.Node} {ss ks : List tree.NodeId}
    {vs : List Spec.Node} (hm : Means vw id v) (hv : Spec.isStarred v = true) (h : KSplit vw ss ks vs) :
    KSplit vw (id :: ss) ks (v :: vs) := by
  have hk := isStarred_not_isKeyword v hv
  refine ⟨?_, ?_⟩
  · simp only [List.filter_cons, hv, ↓reduceIte]
    exact MeansAll.cons hm h.1
  · simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact h.2

theorem KSplit.kw {vw : View} {id : tree.NodeId} {v : Spec.Node} {ss ks : List tree.NodeId}
    {vs : List Spec.Node} (hm : Means vw id v) (hv : Spec.isKeyword v = true) (h : KSplit vw ss ks vs) :
    KSplit vw ss (id :: ks) (v :: vs) := by
  have hk := isKeyword_not_isStarred v hv
  refine ⟨?_, ?_⟩
  · simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact h.1
  · simp only [List.filter_cons, hv, ↓reduceIte]
    exact MeansAll.cons hm h.2

theorem stepF_run (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (N : Spec.Rule)
    (e q : Nat) (v : Spec.Node)
    (hev : Eventually (fun n => StepF st src toks .Comma N n e)
      (.ok (.seq [.tok e, .val (.node v)]) q)) :
    Spec.kindAt (specToks toks) e = some .Comma ∧
      ∃ m, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (m + 1) [] (e + 1) N =
        some (.ok (.val (.node v)) q) := by
  obtain ⟨n0, hn⟩ := hev
  have h := hn n0 (Nat.le_refl _)
  unfold StepF at h
  beta_reduce at h
  by_cases hk : Spec.kindAt (specToks toks) e = some .Comma
  · refine ⟨hk, ?_⟩
    rw [preAlt_yes st (specSrc src) (specToks toks) e n0 .Comma N hk] at h
    cases hr : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n0 [] (e + 1) N with
    | none => simp [hr] at h
    | some r =>
      cases r with
      | ok t q' =>
        simp only [hr, Option.bind_some, tailRes, Option.some.injEq, Spec.Res.ok.injEq,
          Spec.PTree.seq.injEq] at h
        obtain ⟨⟨-, ht⟩, rfl⟩ := h
        cases n0 with
        | zero => simp [Spec.run] at hr
        | succ m => exact ⟨m, by rw [hr]⟩
      | fail => simp [hr, tailRes] at h
      | cutFail => simp [hr, tailRes] at h
      | error => simp [hr, tailRes] at h
  · rw [preAlt_no st (specSrc src) (specToks toks) e n0 .Comma N hk] at h
    simp at h

theorem add_keyword_item_content (toks : alloc.vec.Vec token.Token) (s : Parser)
    (q : argument.KeywordGather) (item_pos : Usize) (value : tree.NodeId) (e : Usize)
    (hr : Room toks) (hq : KwSeqOk toks q) :
    argument.add_keyword_item s q item_pos value e ⦃ q' => q'.«end» = e ∧
      ((∃ h : item_pos.val < s.tokens.val.length, (s.tokens.val[item_pos.val]).kind = .Star) →
        q'.starred.val = q.starred.val ++ [value] ∧ q'.keywords.val = q.keywords.val) ∧
      ((¬ ∃ h : item_pos.val < s.tokens.val.length, (s.tokens.val[item_pos.val]).kind = .Star) →
        q'.keywords.val = q.keywords.val ++ [value] ∧ q'.starred.val = q.starred.val) ⦄ := by
  unfold argument.add_keyword_item
  unfold KwSeqOk at hq
  unfold Room at hr
  step with at_kind_spec s item_pos .Star (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b, hb⟩
  split
  · rename_i hbt
    step*
  · rename_i hbf
    step*

end seedbed_python.parser
