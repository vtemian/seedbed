import Proofs.Parser.Gather
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
  (N : Spec.Rule)

def gatherK (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => (Spec.iterate (GStep st src toks k N n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem sq_gather (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p =
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N).bind
        (gatherK st src toks k N n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor, hl, Spec.Peg.isCut, Bool.or_false]
  rw [Option.bind_assoc]
  congr 1
  funext res
  cases res with
  | ok t q =>
    simp only [gatherK, kont, SQ]
    unfold GStep
    simp only [Spec.exec, Spec.seedFor]
    congr 1
    funext x
    cases x <;> simp [kont, SQ]
  | fail => simp [gatherK]
  | cutFail => simp [gatherK]
  | error => simp [gatherK]

theorem gI_ok (q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (h : IterAns (GStep st src toks k N) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => (Spec.iterate (GStep st src toks k N n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Option.bind_some, kont]
  exact hm n (by scalar_tac)

theorem gI_error (q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (h : IterAns (GStep st src toks k N) toks.val.length [t] q .error) :
    Eventually (fun n => (Spec.iterate (GStep st src toks k N n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [kont]

theorem gI_none (q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (h : IterNone (GStep st src toks k N) f [t] q) :
    (Spec.iterate (GStep st src toks k N f) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) f rest acc) = none := by
  rw [h (toks.val.length + 1)]
  rfl

theorem gatherR_ok (p q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) (.ok t q))
    (h : IterAns (GStep st src toks k N) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) x := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N).bind
        (gatherK st src toks k N n rest acc) := funext (fun n => sq_gather st src toks k N n rest acc p)
  rw [e]
  exact eventually_bind hev (gI_ok st src toks k N q t acc' e' rest acc h hr)

theorem gatherR_error (p q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) (.ok t q))
    (h : IterAns (GStep st src toks k N) toks.val.length [t] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) .error := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N).bind
        (gatherK st src toks k N n rest acc) := funext (fun n => sq_gather st src toks k N n rest acc p)
  rw [e]
  exact eventually_bind hev (gI_error st src toks k N q t rest acc h)

theorem gatherR_none (p q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) (.ok t q))
    (h : IterNone (GStep st src toks k N) f [t] q) :
    SQ st (specSrc src) (specToks toks) f (.gather (.tok k) (.ref N) :: rest) acc p = none := by
  rw [sq_gather]
  cases hr : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] p N with
  | none => rfl
  | some a =>
    have hu := eventually_unique (mono_run st (specSrc src) (specToks toks) p N) hev f hr
    subst hu
    exact gI_none st src toks k N q f t rest acc h

end

end seedbed_python.parser
