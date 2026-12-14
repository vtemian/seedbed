import Proofs.Parser.WithStmtItems
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def parHead (rest : List (Spec.Peg Spec.Rule)) : List (Spec.Peg Spec.Rule) :=
  .tok .Lpar :: withG :: .opt (.tok .Comma) :: .tok .Rpar :: .tok .Colon :: rest

def plHead (rest : List (Spec.Peg Spec.Rule)) : List (Spec.Peg Spec.Rule) :=
  withG :: .tok .Colon :: rest

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem sq_optc_cons (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (e : Nat) :
    SQ st (specSrc src) (specToks toks) n (.opt (.tok .Comma) :: rest) acc e =
      if Spec.kindAt (specToks toks) e = some .Comma
      then SQ st (specSrc src) (specToks toks) n rest (acc ++ [.opt (some (.tok e))]) (e + 1)
      else SQ st (specSrc src) (specToks toks) n rest (acc ++ [.opt none]) e := by
  by_cases h : Spec.kindAt (specToks toks) e = some .Comma
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, h]
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, h]

theorem par_to_rpar (f q e close : Nat) (L : List (Spec.PTree Spec.Value))
    (hkL : Spec.kindAt (specToks toks) q = some .Lpar)
    (hI : ∀ rest acc x,
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) x →
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc (q + 1)) x)
    (hIn : ∀ rest acc, SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e = none →
      SQ st (specSrc src) (specToks toks) f (withG :: rest) acc (q + 1) = none)
    (hform : (Spec.kindAt (specToks toks) e = some .Comma ∧ close = e + 1) ∨
      (Spec.kindAt (specToks toks) e ≠ some .Comma ∧ close = e)) :
    ∃ o, (∀ rest acc x,
        Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.tok .Rpar :: .tok .Colon :: rest)
          (acc ++ [.tok q, .list L, o]) close) x →
        Eventually (fun n => SQ st (specSrc src) (specToks toks) n (parHead rest) acc q) x) ∧
      (∀ rest acc, SQ st (specSrc src) (specToks toks) f (.tok .Rpar :: .tok .Colon :: rest)
          (acc ++ [.tok q, .list L, o]) close = none →
        SQ st (specSrc src) (specToks toks) f (parHead rest) acc q = none) := by
  rcases hform with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · refine ⟨.opt (some (.tok e)), fun rest acc x hx => ?_, fun rest acc hn => ?_⟩
    · unfold parHead
      refine ev_tok_yes st _ _ .Lpar _ acc q hkL (hI _ _ x ?_)
      have : (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.tok .Comma) :: .tok .Rpar :: .tok .Colon :: rest)
          (acc ++ [.tok q] ++ [.list L]) e) = fun n => SQ st (specSrc src) (specToks toks) n
          (.tok .Rpar :: .tok .Colon :: rest) (acc ++ [.tok q, .list L, .opt (some (.tok e))]) (e + 1) := by
        funext n
        rw [sq_optc_cons]
        simp [hk]
      rw [this]
      exact hx
    · unfold parHead
      rw [SQ_tok]
      simp only [hkL, ↓reduceIte]
      refine hIn _ _ ?_
      rw [sq_optc_cons]
      simp only [hk, ↓reduceIte]
      simpa [List.append_assoc] using hn
  · refine ⟨.opt none, fun rest acc x hx => ?_, fun rest acc hn => ?_⟩
    · unfold parHead
      refine ev_tok_yes st _ _ .Lpar _ acc q hkL (hI _ _ x ?_)
      have : (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.tok .Comma) :: .tok .Rpar :: .tok .Colon :: rest)
          (acc ++ [.tok q] ++ [.list L]) close) = fun n => SQ st (specSrc src) (specToks toks) n
          (.tok .Rpar :: .tok .Colon :: rest) (acc ++ [.tok q, .list L, .opt none]) close := by
        funext n
        rw [sq_optc_cons]
        simp [hk]
      rw [this]
      exact hx
    · unfold parHead
      rw [SQ_tok]
      simp only [hkL, ↓reduceIte]
      refine hIn _ _ ?_
      rw [sq_optc_cons]
      simp only [hk, ↓reduceIte]
      simpa [List.append_assoc] using hn

theorem par_full (f q e close : Nat) (L : List (Spec.PTree Spec.Value))
    (hkL : Spec.kindAt (specToks toks) q = some .Lpar)
    (hI : ∀ rest acc x,
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) x →
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc (q + 1)) x)
    (hIn : ∀ rest acc, SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e = none →
      SQ st (specSrc src) (specToks toks) f (withG :: rest) acc (q + 1) = none)
    (hform : (Spec.kindAt (specToks toks) e = some .Comma ∧ close = e + 1) ∨
      (Spec.kindAt (specToks toks) e ≠ some .Comma ∧ close = e))
    (hkR : Spec.kindAt (specToks toks) close = some .Rpar)
    (hkC : Spec.kindAt (specToks toks) (close + 1) = some .Colon) :
    ∃ o, (∀ rest acc x,
        Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest
          (acc ++ [.tok q, .list L, o, .tok close, .tok (close + 1)]) (close + 1 + 1)) x →
        Eventually (fun n => SQ st (specSrc src) (specToks toks) n (parHead rest) acc q) x) ∧
      (∀ rest acc, SQ st (specSrc src) (specToks toks) f rest
          (acc ++ [.tok q, .list L, o, .tok close, .tok (close + 1)]) (close + 1 + 1) = none →
        SQ st (specSrc src) (specToks toks) f (parHead rest) acc q = none) := by
  obtain ⟨o, h1, h2⟩ := par_to_rpar st src toks f q e close L hkL hI hIn hform
  refine ⟨o, fun rest acc x hx => h1 rest acc x ?_, fun rest acc hn => h2 rest acc ?_⟩
  · refine ev_tok_yes st _ _ .Rpar _ _ close hkR (ev_tok_yes st _ _ .Colon _ _ (close + 1) hkC ?_)
    simpa [List.append_assoc] using hx
  · rw [SQ_tok]
    simp only [hkR, ↓reduceIte]
    rw [SQ_tok]
    simp only [hkC, ↓reduceIte]
    simpa [List.append_assoc] using hn

theorem par_fail_R (f q e close : Nat) (L : List (Spec.PTree Spec.Value))
    (hkL : Spec.kindAt (specToks toks) q = some .Lpar)
    (hI : ∀ rest acc x,
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) x →
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc (q + 1)) x)
    (hIn : ∀ rest acc, SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e = none →
      SQ st (specSrc src) (specToks toks) f (withG :: rest) acc (q + 1) = none)
    (hform : (Spec.kindAt (specToks toks) e = some .Comma ∧ close = e + 1) ∨
      (Spec.kindAt (specToks toks) e ≠ some .Comma ∧ close = e))
    (hnR : Spec.kindAt (specToks toks) close ≠ some .Rpar) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (parHead rest) acc q) .fail := by
  obtain ⟨o, h1, -⟩ := par_to_rpar st src toks f q e close L hkL hI hIn hform
  exact h1 rest acc _ (ev_tok_no st _ _ .Rpar _ _ close hnR)

theorem par_fail_C (f q e close : Nat) (L : List (Spec.PTree Spec.Value))
    (hkL : Spec.kindAt (specToks toks) q = some .Lpar)
    (hI : ∀ rest acc x,
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) x →
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc (q + 1)) x)
    (hIn : ∀ rest acc, SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e = none →
      SQ st (specSrc src) (specToks toks) f (withG :: rest) acc (q + 1) = none)
    (hform : (Spec.kindAt (specToks toks) e = some .Comma ∧ close = e + 1) ∨
      (Spec.kindAt (specToks toks) e ≠ some .Comma ∧ close = e))
    (hkR : Spec.kindAt (specToks toks) close = some .Rpar)
    (hnC : Spec.kindAt (specToks toks) (close + 1) ≠ some .Colon) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (parHead rest) acc q) .fail := by
  obtain ⟨o, h1, -⟩ := par_to_rpar st src toks f q e close L hkL hI hIn hform
  exact h1 rest acc _ (ev_tok_yes st _ _ .Rpar _ _ close hkR (ev_tok_no st _ _ .Colon _ _ (close + 1) hnC))

theorem pl_full (f q e : Nat) (L : List (Spec.PTree Spec.Value))
    (hI : ∀ rest acc x,
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) x →
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc q) x)
    (hIn : ∀ rest acc, SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e = none →
      SQ st (specSrc src) (specToks toks) f (withG :: rest) acc q = none)
    (hkC : Spec.kindAt (specToks toks) e = some .Colon) :
    (∀ rest acc x,
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L, .tok e]) (e + 1)) x →
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n (plHead rest) acc q) x) ∧
    (∀ rest acc, SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L, .tok e]) (e + 1) = none →
      SQ st (specSrc src) (specToks toks) f (plHead rest) acc q = none) := by
  refine ⟨fun rest acc x hx => ?_, fun rest acc hn => ?_⟩
  · unfold plHead
    refine hI _ _ x (ev_tok_yes st _ _ .Colon _ _ e hkC ?_)
    simpa [List.append_assoc] using hx
  · unfold plHead
    refine hIn _ _ ?_
    rw [SQ_tok]
    simp only [hkC, ↓reduceIte]
    simpa [List.append_assoc] using hn

theorem pl_fail (q e : Nat) (L : List (Spec.PTree Spec.Value))
    (hI : ∀ rest acc x,
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) x →
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc q) x)
    (hnC : Spec.kindAt (specToks toks) e ≠ some .Colon) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (plHead rest) acc q) .fail := by
  unfold plHead
  exact hI _ _ _ (ev_tok_no st _ _ .Colon _ _ e hnC)

end

end seedbed_python.parser
