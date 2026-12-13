import Proofs.Parser.Gather3
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem iterate_len {V : Type} (stp : Nat → Option (Spec.Res V)) :
    ∀ (k e : Nat) (acc l : List (Spec.PTree V)) (e' : Nat),
      Spec.iterate stp k e acc = some (.ok (.list l) e') → l.length + e ≤ e' + acc.length := by
  intro k
  induction k with
  | zero => intro e acc l e' h; simp [Spec.iterate] at h
  | succ k ih =>
    intro e acc l e' h
    simp only [Spec.iterate] at h
    cases hs : stp e with
    | none => simp [hs] at h
    | some res =>
      cases res with
      | ok t q =>
        simp only [hs, Option.bind_some] at h
        by_cases hq : e < q
        · simp only [hq, ↓reduceIte] at h
          have := ih q (acc ++ [t]) l e' h
          simp only [List.length_append, List.length_singleton] at this
          scalar_tac
        · simp only [hq, ↓reduceIte, Option.some.injEq, Spec.Res.ok.injEq, Spec.PTree.list.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          scalar_tac
      | fail =>
        simp only [hs, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq, Spec.PTree.list.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        scalar_tac
      | cutFail =>
        simp only [hs, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq, Spec.PTree.list.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        scalar_tac
      | error => simp [hs] at h

theorem iterAns_len (stp : Nat → Nat → Option (Spec.Res Spec.Value)) (len : Nat)
    (acc l : List (Spec.PTree Spec.Value)) (e e' : Nat) (h : IterAns stp len acc e (.ok (.list l) e')) :
    l.length + e ≤ e' + acc.length := by
  obtain ⟨n₀, hn⟩ := h
  exact iterate_len (stp n₀) _ _ _ _ _ (hn n₀ (len - e + 1) (Nat.le_refl _) (Nat.lt_succ_self _))

theorem collects_length {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : Collects vw ids acc) : ids.length = acc.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem collects_nodesOf {vw : View} {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)}
    (h : Collects vw ids acc) : Spec.nodesOf (acc.map gUnwrap) = Spec.seconds acc := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [gUnwrap, Spec.nodesOf, Spec.seconds, ih]

theorem sq_semi_newline (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (acc : List (Spec.PTree Spec.Value)) (e : Nat) :
    SQ st src toks n [.opt (.tok .Semi), .tok .Newline] acc e =
      if Spec.kindAt toks e = some .Semi then
        (if Spec.kindAt toks (e + 1) = some .Newline
          then some (.ok (.seq (acc ++ [.opt (some (.tok e)), .tok (e + 1)])) (e + 2)) else some .fail)
      else if Spec.kindAt toks e = some .Newline
        then some (.ok (.seq (acc ++ [.opt none, .tok e])) (e + 1)) else some .fail := by
  by_cases h1 : Spec.kindAt toks e = some .Semi
  · by_cases h2 : Spec.kindAt toks (e + 1) = some .Newline
    · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, h1, h2, Spec.Peg.isCut]
    · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, h1, h2, Spec.Peg.isCut]
  · by_cases h2 : Spec.kindAt toks e = some .Newline
    · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, h2, Spec.Peg.isCut]
    · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, h1, h2, Spec.Peg.isCut]

end seedbed_python.parser
