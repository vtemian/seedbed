import Proofs.Parser.SlicesItem
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

def gatherKS (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => (Spec.iterate (GS st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem sq_gatherS (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p =
      (cx st (specSrc src) (specToks toks) p n elemS).bind
        (gatherKS st src toks n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl, Spec.Peg.isCut, Bool.or_false, cx]
  rw [Option.bind_assoc]
  congr 1
  funext res
  cases res with
  | ok t q =>
    simp only [gatherKS, kont, SQ]
    congr 1
    funext x
    cases x <;> simp [kont, SQ]
  | fail => simp [gatherKS]
  | cutFail => simp [gatherKS]
  | error => simp [gatherKS]

theorem gIS_ok (q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (h : IterAns (GS st src toks) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => (Spec.iterate (GS st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Option.bind_some, kont]
  exact hm n (by scalar_tac)

theorem gIS_error (q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (h : IterAns (GS st src toks) toks.val.length [t] q .error) :
    Eventually (fun n => (Spec.iterate (GS st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [kont]

theorem gIS_none (q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (h : IterNone (GS st src toks) f [t] q) :
    (Spec.iterate (GS st src toks f) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) f rest acc) = none := by
  rw [h (toks.val.length + 1)]
  rfl

theorem gatherRS_ok (p q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemS) (.ok t q))
    (h : IterAns (GS st src toks) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p) x := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemS).bind
        (gatherKS st src toks n rest acc) := funext (fun n => sq_gatherS st src toks n rest acc p)
  rw [e]
  exact eventually_bind hev (gIS_ok st src toks q t acc' e' rest acc h hr)

theorem gatherRS_error (p q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemS) (.ok t q))
    (h : IterAns (GS st src toks) toks.val.length [t] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p) .error := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemS :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemS).bind
        (gatherKS st src toks n rest acc) := funext (fun n => sq_gatherS st src toks n rest acc p)
  rw [e]
  exact eventually_bind hev (gIS_error st src toks q t rest acc h)

theorem gatherRS_none (p q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemS) (.ok t q))
    (h : IterNone (GS st src toks) f [t] q) :
    SQ st (specSrc src) (specToks toks) f (.gather (.tok .Comma) elemS :: rest) acc p = none := by
  rw [sq_gatherS]
  cases hr : cx st (specSrc src) (specToks toks) p f elemS with
  | none => rfl
  | some a =>
    have hu := eventually_unique (cx_mono st (specSrc src) (specToks toks) p elemS) hev f hr
    subst hu
    exact gIS_none st src toks q f t rest acc h

end

end seedbed_python.parser
