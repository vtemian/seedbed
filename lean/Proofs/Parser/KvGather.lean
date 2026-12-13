import Proofs.Parser.KvPair2
import Proofs.Parser.SlicesStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev elemD : Spec.Peg Spec.Rule := .ref .double_starred_kvpair

def GD (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) : Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => Spec.afterSep (Spec.exec (specSrc src) (specToks toks)
    (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] (.tok .Comma) e)
    (fun q' => Spec.exec (specSrc src) (specToks toks)
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) [] elemD q')

theorem gd_mono (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (e : Nat) :
    Mono (fun n => GD st src toks n e) := by
  intro n m h
  unfold GD
  apply Spec.afterSep_le
  · exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ e
  · intro q
    exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ q

theorem gd_yes (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat)
    (hk : Spec.kindAt (specToks toks) e = some .Comma) :
    GD st src toks n e = cx st (specSrc src) (specToks toks) (e + 1) n elemD := by
  simp [GD, cx, Spec.exec, Spec.afterSep, hk]

theorem gd_no (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat)
    (hk : Spec.kindAt (specToks toks) e ≠ some .Comma) :
    GD st src toks n e = some .fail := by
  simp [GD, Spec.exec, Spec.afterSep, hk]


section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

def gatherKD (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => (Spec.iterate (GD st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem sq_gatherD (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p =
      (cx st (specSrc src) (specToks toks) p n elemD).bind
        (gatherKD st src toks n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl, Spec.Peg.isCut, Bool.or_false, cx]
  rw [Option.bind_assoc]
  congr 1
  funext res
  cases res with
  | ok t q =>
    simp only [gatherKD, kont, SQ]
    congr 1
    funext x
    cases x <;> simp [kont, SQ]
  | fail => simp [gatherKD]
  | cutFail => simp [gatherKD]
  | error => simp [gatherKD]

theorem gID_ok (q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (h : IterAns (GD st src toks) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => (Spec.iterate (GD st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Option.bind_some, kont]
  exact hm n (by scalar_tac)

theorem gID_error (q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (h : IterAns (GD st src toks) toks.val.length [t] q .error) :
    Eventually (fun n => (Spec.iterate (GD st src toks n) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [kont]

theorem gID_none (q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (h : IterNone (GD st src toks) f [t] q) :
    (Spec.iterate (GD st src toks f) (toks.val.length + 1) q [t]).bind
      (kont st (specSrc src) (specToks toks) f rest acc) = none := by
  rw [h (toks.val.length + 1)]
  rfl

theorem gatherRD_ok (p q : Nat) (t : Spec.PTree Spec.Value) (acc' : List (Spec.PTree Spec.Value)) (e' : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemD) (.ok t q))
    (h : IterAns (GD st src toks) toks.val.length [t] q (.ok (.list acc') e'))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list acc']) e') x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p) x := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemD).bind
        (gatherKD st src toks n rest acc) := funext (fun n => sq_gatherD st src toks n rest acc p)
  rw [e]
  exact eventually_bind hev (gID_ok st src toks q t acc' e' rest acc h hr)

theorem gatherRD_error (p q : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemD) (.ok t q))
    (h : IterAns (GD st src toks) toks.val.length [t] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p) .error := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok .Comma) elemD :: rest) acc p) =
      fun n => (cx st (specSrc src) (specToks toks) p n elemD).bind
        (gatherKD st src toks n rest acc) := funext (fun n => sq_gatherD st src toks n rest acc p)
  rw [e]
  exact eventually_bind hev (gID_error st src toks q t rest acc h)

theorem gatherRD_none (p q f : Nat) (t : Spec.PTree Spec.Value) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemD) (.ok t q))
    (h : IterNone (GD st src toks) f [t] q) :
    SQ st (specSrc src) (specToks toks) f (.gather (.tok .Comma) elemD :: rest) acc p = none := by
  rw [sq_gatherD]
  cases hr : cx st (specSrc src) (specToks toks) p f elemD with
  | none => rfl
  | some a =>
    have hu := eventually_unique (cx_mono st (specSrc src) (specToks toks) p elemD) hev f hr
    subst hu
    exact gID_none st src toks q f t rest acc h

end


end seedbed_python.parser
