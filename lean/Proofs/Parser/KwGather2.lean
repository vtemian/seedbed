import Proofs.Parser.KwGather
import Proofs.Parser.ListRepeat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem KSplit.append {vw : View} {s1 k1 s2 k2 : List tree.NodeId} {v1 v2 : List Spec.Node}
    (h1 : KSplit vw s1 k1 v1) (h2 : KSplit vw s2 k2 v2) : KSplit vw (s1 ++ s2) (k1 ++ k2) (v1 ++ v2) := by
  refine ⟨?_, ?_⟩
  · rw [List.filter_append]
    exact MeansAll.append h1.1 h2.1
  · rw [List.filter_append]
    exact MeansAll.append h1.2 h2.2

theorem add_first_content (toks : alloc.vec.Vec token.Token) (s : Parser) (pos e : Usize) (value : tree.NodeId)
    (hr : Room toks) (hgd : Good toks s) (hp : pos.val ≤ toks.val.length) (he : e.val ≤ toks.val.length)
    (v : Spec.Node)
    (hsh : (Spec.kindAt (specToks toks) pos.val = some .Star ∧ Spec.isStarred v = true) ∨
      (Spec.kindAt (specToks toks) pos.val ≠ some .Star ∧ Spec.isKeyword v = true))
    (hmv : Means (viewOf s) value v) :
    argument.add_keyword_item s ⟨alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new tree.NodeId, pos⟩ pos value e
      ⦃ q' => KwSeqOk toks q' ∧ q'.«end» = e ∧ KSplit (viewOf s) q'.starred.val q'.keywords.val [v] ∧
        q'.starred.val.length + q'.keywords.val.length = 1 ∧
        (∀ id ∈ q'.starred.val ++ q'.keywords.val, id = value) ⦄ := by
  have hq : KwSeqOk toks ⟨alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new tree.NodeId, pos⟩ := by
    unfold KwSeqOk
    simp [alloc.vec.Vec.new]
    exact hp
  have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := by simp [alloc.vec.Vec.new]
  step with add_keyword_item_content toks s _ pos value e hr hq as ⟨q1, hq1e, hq1s, hq1n⟩
  by_cases hS : ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = .Star
  · obtain ⟨hlt, hkk⟩ := hS
    obtain ⟨hs1, hs2⟩ := hq1s hlt hkk
    have hkS := kindAt_of_at toks s pos.val .Star hgd.1 hlt hkk
    have hvS : Spec.isStarred v = true := by
      rcases hsh with ⟨-, hv⟩ | ⟨hne, -⟩
      · exact hv
      · exact absurd hkS hne
    simp only [hnew] at hs1 hs2
    refine ⟨⟨by rw [hq1e]; exact he, by simp [hs1, hs2]⟩, hq1e, ?_, ?_, ?_⟩
    · rw [hs1, hs2]
      exact KSplit.star hmv hvS (KSplit.nil _)
    · simp [hs1, hs2]
    · intro id hid
      simp [hs1, hs2] at hid
      exact hid
  · obtain ⟨hs1, hs2⟩ := hq1n hS
    have hkS := kindAt_of_not_at toks s pos.val .Star hgd.1 hS
    have hvK : Spec.isKeyword v = true := by
      rcases hsh with ⟨hk, -⟩ | ⟨-, hv⟩
      · exact absurd hk hkS
      · exact hv
    simp only [hnew] at hs1 hs2
    refine ⟨⟨by rw [hq1e]; exact he, by simp [hs1, hs2]⟩, hq1e, ?_, ?_, ?_⟩
    · rw [hs1, hs2]
      exact KSplit.kw hmv hvK (KSplit.nil _)
    · simp [hs1, hs2]
    · intro id hid
      simp [hs1, hs2] at hid
      exact hid

end seedbed_python.parser
