import Proofs.Parser.PatKeywordNames
import Proofs.Parser.PatMappingNode
import Proofs.Parser.ImportDottedValue
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem keyword_ranges_loop_content (h32 : U32.max < Usize.max) (s : Parser)
    (keys : Slice (Option tree.NodeId)) (K : Nat) (ranges : alloc.vec.Vec text.TextRange)
    (index : Usize) (hr : ranges.val.length ≤ index.val)
    (kn : List (Option Spec.Node))
    (hm : (keys.val.drop index.val).mapM (omm (viewOf s) K) = some kn)
    (hn : ∀ k ∈ kn, ∃ nm, k = some (.name .Load nm)) :
    pattern.keyword_ranges_loop s keys ranges index ⦃ v =>
      v.val.map specSpan = ranges.val.map specSpan ++ Spec.keywordNames kn ⦄ := by
  unfold pattern.keyword_ranges_loop
  dsimp only
  split
  · rename_i hlt
    have hlt' : index.val < keys.val.length := by scalar_tac
    step as ⟨item, hitem⟩
    have hd : keys.val.drop index.val = keys.val[index.val] :: keys.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt']
    rw [hd, List.mapM_cons] at hm
    cases hrest : (keys.val.drop (index.val + 1)).mapM (omm (viewOf s) K) with
    | none =>
      cases hk : keys.val[index.val] with
      | none => rw [hk] at hm; simp [omm_none, hrest] at hm
      | some key => rw [hk] at hm; cases hmk : meaning (viewOf s) K key <;> simp [omm_some, hmk, hrest] at hm
    | some kn' =>
      cases hk : keys.val[index.val] with
      | none =>
        rw [hk] at hitem hm
        subst hitem
        simp only [omm_none, hrest] at hm
        simp at hm
        subst hm
        simp only []
        step as ⟨i1, hi1⟩
        step with keyword_ranges_loop_content h32 s keys K ranges i1 (by scalar_tac) kn' (by rw [hi1]; exact hrest)
          (fun k hk => hn k (List.mem_cons_of_mem _ hk)) as ⟨v, hv⟩
        simp [hv, Spec.keywordNames]
      | some key =>
        rw [hk] at hitem hm
        subst hitem
        cases hmk : meaning (viewOf s) K key with
        | none => simp [omm_some, hmk, hrest] at hm
        | some nd =>
          simp [omm_some, hmk, hrest] at hm
          subst hm
          obtain ⟨nm, hnm⟩ := hn (some nd) (by simp)
          have hnd : nd = .name .Load nm := by simpa using hnm
          subst hnd
          simp only []
          step with node_text_range_name h32 s key nm .Load ⟨K, hmk⟩ as ⟨tr, htr⟩
          step as ⟨ranges1, hr1⟩
          step as ⟨i1, hi1⟩
          step with keyword_ranges_loop_content h32 s keys K ranges1 i1 (by rw [hr1]; simp; scalar_tac) kn'
            (by rw [hi1]; exact hrest) (fun k hk => hn k (List.mem_cons_of_mem _ hk)) as ⟨v, hv⟩
          simp [hv, hr1, htr, Spec.keywordNames]
  · step*
    have : keys.val.length ≤ index.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this] at hm
    subst hm
    simp [Spec.keywordNames]
termination_by keys.val.length - index.val
decreasing_by all_goals scalar_decr_tac

theorem keyword_ranges_content (h32 : U32.max < Usize.max) (s : Parser)
    (keys : Slice (Option tree.NodeId)) (K : Nat) (kn : List (Option Spec.Node))
    (hm : keys.val.mapM (omm (viewOf s) K) = some kn)
    (hn : ∀ k ∈ kn, ∃ nm, k = some (.name .Load nm)) :
    pattern.keyword_ranges s keys ⦃ v => v.val.map specSpan = Spec.keywordNames kn ⦄ := by
  unfold pattern.keyword_ranges
  step with keyword_ranges_loop_content h32 s keys K (alloc.vec.Vec.new text.TextRange) 0#usize
    (by simp [alloc.vec.Vec.new]) kn (by simpa using hm) hn as ⟨v, hv⟩
  simpa [alloc.vec.Vec.new] using hv

theorem match_class_means (l : View) (id cls : tree.NodeId) (pl kl : tree.NodeList) (al : tree.IdentifierList)
    (range : text.TextRange) (ps ks : List tree.NodeId) (names : List text.TextRange) (cn : Spec.Node)
    (pn vn : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hsp : slice l.lists pl.start.val pl.len.val = some ps)
    (hsk : slice l.lists kl.start.val kl.len.val = some ks)
    (hsi : slice l.ids al.start.val al.len.val = some names)
    (hc : meaning l k cls = some cn) (hmp : ps.mapM (meaning l k) = some pn)
    (hmv : ks.mapM (meaning l k) = some vn) :
    Means (l.push ⟨.Pattern (.MatchClass cls pl al kl), range⟩) id
      (.matchClass cn pn (names.map specSpan) vn (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Pattern (.MatchClass cls pl al kl), range⟩
  have hc' := meaning_le hsub k cls cn hc
  have hmp' : ps.mapM (meaning ⟨l.nodes ++ [⟨.Pattern (.MatchClass cls pl al kl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some pn := listMapM_le (fun a => meaning_le hsub k a) ps pn hmp
  have hmv' : ks.mapM (meaning ⟨l.nodes ++ [⟨.Pattern (.MatchClass cls pl al kl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some vn := listMapM_le (fun a => meaning_le hsub k a) ks vn hmv
  simp only [View.push] at hc'
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hsp, hsk, hsi, Option.bind_some, hmp', hmv', hc']
  rfl

end seedbed_python.parser
