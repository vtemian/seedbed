import Proofs.Parser.TstringHelpers
import Proofs.Parser.StringContent
import Proofs.Parser.StringJoined
import Proofs.Parser.StringPartContent
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem pieces_added_eq (total extra : Usize) :
    string.pieces_added total extra ⦃ r => r.val = Spec.addPieces total.val extra.val ⦄ := by
  unfold string.pieces_added
  split
  · rename_i h
    simp only [WP.spec_ok, Spec.addPieces]
    have : total.val ≥ 2 := by scalar_tac
    simp [this]
  · rename_i h
    split
    · rename_i h2
      simp only [WP.spec_ok, Spec.addPieces]
      have : extra.val ≥ 2 := by scalar_tac
      simp [this]
    · rename_i h2
      step as ⟨sum, hsum⟩
      split
      · rename_i h3
        simp only [WP.spec_ok, Spec.addPieces]
        have h1 : ¬ total.val ≥ 2 := by scalar_tac
        have h2' : ¬ extra.val ≥ 2 := by scalar_tac
        have h3' : total.val + extra.val ≥ 2 := by scalar_tac
        simp [h1, h2', h3']
      · rename_i h3
        simp only [WP.spec_ok, Spec.addPieces]
        have h1 : ¬ total.val ≥ 2 := by scalar_tac
        have h2' : ¬ extra.val ≥ 2 := by scalar_tac
        have h3' : ¬ total.val + extra.val ≥ 2 := by scalar_tac
        simp [h1, h2', h3']
        scalar_tac

theorem add_pieces_zero (c : Nat) (h : c ≤ 2) : Spec.addPieces c 0 = c := by
  unfold Spec.addPieces
  split <;> rename_i h1
  · simp at h1
    scalar_tac
  · split <;> rename_i h2
    · scalar_tac
    · rfl

theorem add_pieces_le (c e : Nat) : Spec.addPieces c e ≤ 2 := by
  unfold Spec.addPieces
  split <;> try scalar_tac
  split <;> scalar_tac

theorem piece_loop_step (src : List Nat) (e : Nat) (raw : Bool) (f i : Nat) (named : Bool)
    (last start count byte : Nat) (hi : i < e) (hle : e ≤ src.length) (hs : src[i]? = some byte) :
    Spec.pieceLoop src e raw (f + 1) ⟨i, named, last⟩ start count =
      (if (pairModel src e raw i named last byte).2.2 > start then
        Spec.pieceLoop src e raw f ⟨(pairModel src e raw i named last byte).1,
            (pairModel src e raw i named last byte).2.1, (pairModel src e raw i named last byte).2.2⟩
          (pairModel src e raw i named last byte).2.2
          (Spec.addPieces count (if Spec.textIsEmpty src ⟨start, (pairModel src e raw i named last byte).2.2⟩ raw
            then 0 else 1))
      else Spec.pieceLoop src e raw f ⟨(pairModel src e raw i named last byte).1,
            (pairModel src e raw i named last byte).2.1, (pairModel src e raw i named last byte).2.2⟩
          start count) := by
  have hnext : Spec.pairStep src e raw ⟨i, named, last⟩ =
      ⟨(pairModel src e raw i named last byte).1, (pairModel src e raw i named last byte).2.1,
        (pairModel src e raw i named last byte).2.2⟩ := by
    simp only [Spec.pairStep, pairModel, hs, Option.getD_some]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  simp only [Spec.pieceLoop, hi, hle, decide_true, Bool.and_self, ↓reduceIte, hnext]

theorem piece_count_loop_eq (source : Slice U8) (e : Usize) (raw : Bool) :
    ∀ (F : Nat) (index : Usize) (named : Bool) (last start count : Usize), e.val - index.val < F →
      count.val ≤ 2 →
      string.piece_count_loop source e raw index named last start count ⦃ r =>
        (r.1.val, r.2.val) = Spec.pieceLoop (specSrc source) e.val raw F ⟨index.val, named, last.val⟩
          start.val count.val ⦄ := by
  intro F
  induction F with
  | zero => intro index named last start count h hc; scalar_tac
  | succ F ih =>
    intro index named last start count h hc
    have hlen := Slice.len_val source
    unfold string.piece_count_loop
    split
    · rename_i hi
      dsimp only
      split
      · rename_i hle
        have hlt : index.val < source.val.length := by scalar_tac
        have hs : (specSrc source)[index.val]? = some (source.val[index.val]'hlt).val := by
          simp [specSrc, hlt]
        have hle' : e.val ≤ (specSrc source).length := by simp [specSrc]; scalar_tac
        step with WP.spec_and (pair_step_eq source e raw ⟨index, named, last⟩ _ (by scalar_tac) (by scalar_tac) hs)
          (pair_step_spec source e raw ⟨index, named, last⟩ (by scalar_tac) (by scalar_tac)) as ⟨scan, hm, hlt1, hle1⟩
        have h1 := congrArg Prod.fst hm
        have h2 := congrArg (fun x => x.2.1) hm
        have h3 := congrArg (fun x => x.2.2) hm
        simp only [] at h1 h2 h3
        rw [piece_loop_step _ _ _ _ _ _ _ _ _ _ (by scalar_tac) hle' hs]
        rw [← h1, ← h2, ← h3]
        split
        · rename_i hg
          have hg' : scan.last.val > start.val := by scalar_tac
          step with text_is_empty_eq source { start := start, «end» := scan.last } raw as ⟨b, hb⟩
          simp only [hg', ↓reduceIte]
          split
          · rename_i hbt
            have hb' : Spec.textIsEmpty (specSrc source) ⟨start.val, scan.last.val⟩ raw = true := by
              rw [← hbt]; exact hb.symm
            step with ih scan.index scan.named scan.last scan.last count (by scalar_tac) hc as ⟨r, hr⟩
            simp only [hb', ↓reduceIte, add_pieces_zero _ hc]
            exact hr
          · rename_i hbt
            have hb' : Spec.textIsEmpty (specSrc source) ⟨start.val, scan.last.val⟩ raw = false := by
              have hb2 : b = Spec.textIsEmpty (specSrc source) ⟨start.val, scan.last.val⟩ raw := hb
              rw [← hb2]; simpa using hbt
            step with pieces_added_eq count 1#usize as ⟨c1, hc1⟩
            step with ih scan.index scan.named scan.last scan.last c1 (by scalar_tac) (by rw [hc1]; exact add_pieces_le _ _) as ⟨r, hr⟩
            simp only [hb', Bool.false_eq_true, ↓reduceIte]
            rw [hr, hc1]
        · rename_i hg
          have hg' : ¬ scan.last.val > start.val := by scalar_tac
          simp only [hg', ↓reduceIte]
          step with ih scan.index scan.named scan.last start count (by scalar_tac) hc as ⟨r, hr⟩
          exact hr
      · rename_i hle
        have : ¬ e.val ≤ (specSrc source).length := by simp [specSrc]; scalar_tac
        simp [Spec.pieceLoop, this]
    · rename_i hi
      simp [Spec.pieceLoop, show ¬ index.val < e.val by scalar_tac]

theorem piece_count_eq (source : Slice U8) (range : text.TextRange) (raw : Bool) :
    string.piece_count source range raw ⦃ r =>
      r.val = Spec.pieceCount (specSrc source) (specSpan range) raw ⦄ := by
  unfold string.piece_count
  step with piece_count_loop_eq source range.«end» raw (range.«end».val + 1) range.start false range.start
    range.start 0#usize (by scalar_tac) (by simp) as ⟨start, count, hp⟩
  have hs : start.val = (Spec.pieceLoop (specSrc source) range.«end».val raw (range.«end».val + 1)
      ⟨range.start.val, false, range.start.val⟩ range.start.val 0).1 := congrArg Prod.fst hp
  have hc : count.val = (Spec.pieceLoop (specSrc source) range.«end».val raw (range.«end».val + 1)
      ⟨range.start.val, false, range.start.val⟩ range.start.val 0).2 := congrArg Prod.snd hp
  have hdef : Spec.pieceCount (specSrc source) (specSpan range) raw =
      (if (Spec.pieceLoop (specSrc source) range.«end».val raw (range.«end».val + 1)
          ⟨range.start.val, false, range.start.val⟩ range.start.val 0).1 < range.«end».val &&
        !Spec.textIsEmpty (specSrc source) ⟨(Spec.pieceLoop (specSrc source) range.«end».val raw
          (range.«end».val + 1) ⟨range.start.val, false, range.start.val⟩ range.start.val 0).1,
          range.«end».val⟩ raw
      then Spec.addPieces (Spec.pieceLoop (specSrc source) range.«end».val raw (range.«end».val + 1)
          ⟨range.start.val, false, range.start.val⟩ range.start.val 0).2 1
      else (Spec.pieceLoop (specSrc source) range.«end».val raw (range.«end».val + 1)
          ⟨range.start.val, false, range.start.val⟩ range.start.val 0).2) := rfl
  rw [hdef, ← hs, ← hc]
  split
  · rename_i hlt
    step with text_is_empty_eq source { range with start := start } raw as ⟨b, hb⟩
    have hb2 : b = Spec.textIsEmpty (specSrc source) ⟨start.val, range.«end».val⟩ raw := hb
    have hlt' : start.val < range.«end».val := by scalar_tac
    split
    · rename_i hbt
      rw [hb2] at hbt
      simp [hlt', hbt]
    · rename_i hbt
      rw [hb2] at hbt
      have hbt' : Spec.textIsEmpty (specSrc source) ⟨start.val, range.«end».val⟩ raw = false := by simpa using hbt
      step with pieces_added_eq count 1#usize as ⟨c1, hc1⟩
      simp [hlt', hbt', hc1]
  · rename_i hlt
    have hlt' : ¬ start.val < range.«end».val := by scalar_tac
    simp [hlt']

theorem text_pieces_loop_eq (h32 : U32.max < Usize.max) (source : Slice U8) (s : Parser)
    (nodes : Slice tree.NodeId) (raw : Bool) :
    ∀ (n : Nat) (total index : Usize) (ns : List Spec.Node), nodes.length - index.val < n →
      index.val ≤ nodes.length → total.val ≤ 2 →
      MeansAll (viewOf s) (nodes.val.drop index.val) ns →
      string.text_pieces_loop source s nodes raw total index ⦃ r =>
        r.val = Spec.textPieces (specSrc source) raw ns total.val ⦄ := by
  intro n
  induction n with
  | zero => intro total index ns h; scalar_tac
  | succ n ih =>
    intro total index ns hn hi ht hm
    have hl := Slice.len_val nodes
    unfold string.text_pieces_loop
    dsimp only
    split
    · rename_i hlt
      have hlt' : index.val < nodes.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt'] at hm
      obtain ⟨v1, ns', hns, hm1, hm2⟩ := hm.uncons
      subst hns
      step as ⟨ni, hni⟩
      have hmn : Means (viewOf s) ni v1 := by rw [hni]; exact hm1
      step with shape_of_spec h32 s ni as ⟨sh, hsh⟩
      split
      · rename_i lit uni
        obtain ⟨lit0, rr, hnode, hlr, hlk⟩ := hsh
        obtain ⟨c, hc, hv⟩ := means_constant hnode hmn
        subst hv
        step with piece_count_eq source lit.range raw as ⟨pc, hpc⟩
        step with pieces_added_eq total pc as ⟨t1, ht1⟩
        step as ⟨ix, hix⟩
        step with ih t1 ix ns' (by scalar_tac) (by scalar_tac) (by rw [ht1]; exact add_pieces_le _ _) (by rw [hix]; exact hm2) as ⟨r, hr⟩
        rw [hr, ht1]
        simp only [Spec.textPieces]
        rw [hpc, hlr]
      · obtain ⟨rr, hnode⟩ := hsh
        obtain ⟨vs, hn, _⟩ := means_joined hnode hmn
        subst hn
        simp [Spec.textPieces]
      · obtain ⟨ho1, ho2⟩ := means_other hsh hmn
        cases v1 <;> first | exact absurd rfl (ho1 _ _) | simp [Spec.textPieces]
    · rename_i hge
      have hge' : nodes.val.length ≤ index.val := by scalar_tac
      rw [List.drop_eq_nil_of_le hge'] at hm
      have := MeansAll.length_eq hm
      have hns : ns = [] := List.eq_nil_of_length_eq_zero (by simpa using this)
      subst hns
      simp [Spec.textPieces]

theorem text_pieces_eq (h32 : U32.max < Usize.max) (source : Slice U8) (s : Parser)
    (nodes : Slice tree.NodeId) (raw : Bool) (ns : List Spec.Node)
    (hm : MeansAll (viewOf s) nodes.val ns) :
    string.text_pieces source s nodes raw ⦃ r =>
      r.val = Spec.textPieces (specSrc source) raw ns 0 ⦄ := by
  unfold string.text_pieces
  have := text_pieces_loop_eq h32 source s nodes raw (nodes.length + 1) 0#usize 0#usize ns (by scalar_tac)
    (by scalar_tac) (by simp) (by simpa using hm)
  exact this

end seedbed_python.parser
