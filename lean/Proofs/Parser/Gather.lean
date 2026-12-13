import Proofs.Parser.StarExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def gUnwrap : Spec.PTree Spec.Value → Spec.PTree Spec.Value
  | .seq [_, t] => t
  | t => t

def gRes : Spec.Res Spec.Value → Spec.Res Spec.Value
  | .ok t q => .ok (gUnwrap t) q
  | .fail => .fail
  | .cutFail => .cutFail
  | .error => .error

def gList (pre : List (Spec.PTree Spec.Value)) : Spec.Res Spec.Value → Spec.Res Spec.Value
  | .ok (.list a) q => .ok (.list (pre ++ a.map gUnwrap)) q
  | r => r

def GStep (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
    (N : Spec.Rule) : Nat → Nat → Option (Spec.Res Spec.Value) := fun n e =>
  Spec.afterSep (Spec.exec (specSrc src) (specToks toks)
    (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] (.tok k) e)
    (fun q' => Spec.exec (specSrc src) (specToks toks)
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] (.ref N) q')

theorem gstep_eq (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
    (N : Spec.Rule) (n e : Nat) :
    GStep st src toks k N n e = (StepF st src toks k N n e).map gRes := by
  unfold GStep StepF
  by_cases hk : Spec.kindAt (specToks toks) e = some k
  · simp only [cx, preAlt, Spec.exec, Spec.execSeq, Spec.seedFor, Spec.afterSep, hk, ↓reduceIte,
      Option.bind_some, Spec.Peg.isCut, Bool.or_false]
    cases hr : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (e + 1) N with
    | none => rfl
    | some r =>
      cases r with
      | cutFail => exact absurd (run_shaped (Spec.grammar st) _ _ n [] (e + 1) N _ hr) (by simp [Shaped])
      | ok t q => simp [gRes, gUnwrap]
      | fail => simp [gRes]
      | error => simp [gRes]
  · simp [cx, preAlt, Spec.exec, Spec.execSeq, Spec.seedFor, Spec.afterSep, hk, gRes]

theorem iterate_gmap (stp stpG : Nat → Option (Spec.Res Spec.Value))
    (h : ∀ e, stpG e = (stp e).map gRes) :
    ∀ K p (acc pre : List (Spec.PTree Spec.Value)),
      Spec.iterate stpG K p (pre ++ acc.map gUnwrap) = (Spec.iterate stp K p acc).map (gList pre)
  | 0, _, _, _ => rfl
  | K + 1, p, acc, pre => by
    simp only [Spec.iterate, h p]
    cases hs : stp p with
    | none => rfl
    | some res =>
      cases res with
      | ok t q =>
        by_cases hq : p < q
        · simp only [Option.map_some, Option.bind_some, gRes, hq, ↓reduceIte]
          have := iterate_gmap stp stpG h K q (acc ++ [t]) pre
          rw [List.map_append, ← List.append_assoc] at this
          simpa using this
        · simp [gRes, hq, gList]
      | fail => simp [gRes, gList]
      | cutFail => simp [gRes, gList]
      | error => simp [gRes, gList]

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
  (N : Spec.Rule)

theorem giterAns_of_iterAns (len e : Nat) (t0 : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value))
    (e' : Nat) (h : IterAns (StepF st src toks k N) len [] e (.ok (.list acc') e')) :
    IterAns (GStep st src toks k N) len [t0] e (.ok (.list (t0 :: acc'.map gUnwrap)) e') := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n kk hn' hk => ?_⟩
  have := iterate_gmap (StepF st src toks k N n) (GStep st src toks k N n)
    (fun e => gstep_eq st src toks k N n e) kk e [] [t0]
  simp only [List.map_nil, List.append_nil] at this
  rw [this, hn n kk hn' hk]
  rfl

theorem giterAns_of_error (len e : Nat) (t0 : Spec.PTree Spec.Value)
    (h : IterAns (StepF st src toks k N) len [] e .error) :
    IterAns (GStep st src toks k N) len [t0] e .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n kk hn' hk => ?_⟩
  have := iterate_gmap (StepF st src toks k N n) (GStep st src toks k N n)
    (fun e => gstep_eq st src toks k N n e) kk e [] [t0]
  simp only [List.map_nil, List.append_nil] at this
  rw [this, hn n kk hn' hk]
  rfl

theorem giterNone_of_none (f e : Nat) (t0 : Spec.PTree Spec.Value)
    (h : IterNone (StepF st src toks k N) f [] e) : IterNone (GStep st src toks k N) f [t0] e := by
  intro kk
  have := iterate_gmap (StepF st src toks k N f) (GStep st src toks k N f)
    (fun e => gstep_eq st src toks k N f e) kk e [] [t0]
  simp only [List.map_nil, List.append_nil] at this
  rw [this, h kk]
  rfl

end

end seedbed_python.parser
