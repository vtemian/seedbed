import Proofs.CheckEscapeString
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

def NestAbs (n : check.Nest) (st : List Bool) : Prop :=
  n.depth.val ≤ n.raws.val.length ∧ st = (n.raws.val.take n.depth.val).reverse

theorem take_set_succ {α : Type} (l : List α) (d : Nat) (x : α) (h : d < l.length) :
    (l.set d x).take (d + 1) = l.take d ++ [x] := by
  induction l generalizing d with
  | nil => simp at h
  | cons a l ih =>
    cases d with
    | zero => simp
    | succ d =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      congr 1
      exact ih d (by simpa using h)

theorem take_succ_getElem {α : Type} (l : List α) (k : Nat) (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

theorem enter_string_eq (source : Slice U8) (tok : token.Token) (nest : check.Nest) (st : List Bool)
    (hinv : NestAbs nest st) (hlen : nest.raws.val.length < Usize.max) :
    check.enter_string source tok nest ⦃ n =>
      NestAbs n ((Spec.Check.stringPrefix (parser.specSrc source) tok.range.start.val
        tok.range.«end».val).raw :: st) ∧
      n.raws.val.length ≤ nest.raws.val.length + 1 ⦄ := by
  unfold check.enter_string
  step with string_prefix_eq source tok.range.start tok.range.«end» as ⟨p, h1, h2, h3⟩
  rw [← h2]
  obtain ⟨hd, hst⟩ := hinv
  split
  next hlt =>
    have hlt' : nest.depth.val < nest.raws.val.length := by scalar_tac
    step as ⟨x, hx, hxy⟩
    obtain ⟨x1, x2⟩ := x
    dsimp only at hxy ⊢
    subst hxy
    step as ⟨i1, hi1⟩
    simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
    rw [hi1]
    show p.raw :: st = (List.take (nest.depth.val + 1) (nest.raws.set nest.depth p.raw).val).reverse
    rw [alloc.vec.Vec.set_val_eq, take_set_succ _ _ _ hlt', hst]
    simp
  next hge =>
    have hge' : nest.depth.val = nest.raws.val.length := by scalar_tac
    step as ⟨v, hv⟩
    step as ⟨i1, hi1⟩
    refine ⟨⟨by rw [hv]; simp; scalar_tac, ?_⟩, by rw [hv]; simp⟩
    rw [hv, hi1, hst, hge']
    rw [List.take_length, List.take_of_length_le (l := nest.raws.val ++ [p.raw]) (by simp)]
    simp

theorem tail_reverse_take (l : List Bool) (d : Nat) (hd : d ≤ l.length) (h0 : 0 < d) :
    ((l.take d).reverse).tail = (l.take (d - 1)).reverse := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by scalar_tac⟩
  rw [Nat.add_sub_cancel, take_succ_getElem l k (by scalar_tac)]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.tail_cons]

theorem leave_string_eq (nest : check.Nest) (st : List Bool) (hinv : NestAbs nest st) :
    check.leave_string nest ⦃ n => NestAbs n st.tail ∧ n.raws = nest.raws ⦄ := by
  unfold check.leave_string
  obtain ⟨hd, hst⟩ := hinv
  split
  next hpos =>
    step as ⟨i, hi⟩
    have hpos' : 0 < nest.depth.val := by scalar_tac
    refine ⟨by scalar_tac, ?_⟩
    show st.tail = (nest.raws.val.take i.val).reverse
    rw [hst, tail_reverse_take _ _ hd hpos', hi]
  next hpos =>
    simp only [WP.spec_ok]
    have : nest.depth.val = 0 := by scalar_tac
    simp only [NestAbs]
    refine ⟨⟨hd, ?_⟩, trivial⟩
    rw [hst, this]
    simp

theorem top_is_raw_eq (nest : check.Nest) (st : List Bool) (hinv : NestAbs nest st) :
    check.top_is_raw nest ⦃ b => b = st.headD false ⦄ := by
  unfold check.top_is_raw
  obtain ⟨hd, hst⟩ := hinv
  split
  next hpos =>
    dsimp only
    split
    next hle =>
      have hpos' : 0 < nest.depth.val := by scalar_tac
      obtain ⟨k, hk⟩ : ∃ k, nest.depth.val = k + 1 := ⟨nest.depth.val - 1, by scalar_tac⟩
      step as ⟨i1, hi1⟩
      step as ⟨b, hb⟩
      have hik : i1.val = k := by scalar_tac
      rw [hst, hk, take_succ_getElem _ _ (by scalar_tac)]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.headD_cons]
      simp [hb, hik]
    next hle =>
      scalar_tac
  next hpos =>
    simp only [WP.spec_ok]
    have : nest.depth.val = 0 := by scalar_tac
    rw [hst, this]
    simp

end seedbed_python.checkpass
