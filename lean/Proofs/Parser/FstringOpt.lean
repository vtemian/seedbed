import Proofs.Parser.Optional
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

def fsOptRefK (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => SQ st src toks n rest (acc ++ [.opt (some t)]) q
  | .fail => SQ st src toks n rest (acc ++ [.opt none]) p
  | .cutFail => SQ st src toks n rest (acc ++ [.opt none]) p
  | .error => some .error

theorem SQ_opt_ref (n : Nat) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n (.opt (.ref N) :: rest) acc p =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (fsOptRefK st src toks n rest acc p) := by
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor]
  cases hx : Spec.run (Spec.grammar st) src toks n [] p N with
  | none => rfl
  | some res => cases res <;> simp [fsOptRefK, Spec.optRes, SQ, Spec.Peg.isCut]

theorem SQ_opt_tok (n : Nat) (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n (.opt (.tok k) :: rest) acc p =
      if Spec.kindAt toks p = some k then SQ st src toks n rest (acc ++ [.opt (some (.tok p))]) (p + 1)
      else SQ st src toks n rest (acc ++ [.opt none]) p := by
  simp only [SQ, Spec.execSeq, Spec.exec]
  split <;> simp [Spec.optRes, Spec.Peg.isCut]

theorem lift_optref_hit (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p q : Nat) (t : Spec.PTree Spec.Value) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) (.ok t q))
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.opt (some t)]) q) f Q L r) :
    Agree (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) f Q L r := by
  simp only [SQ_opt_ref]
  exact agree_bind (mono_run st src toks p N) hev h

theorem lift_optref_miss (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) .fail)
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.opt none]) p) f Q L r) :
    Agree (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) f Q L r := by
  simp only [SQ_opt_ref]
  exact agree_bind (mono_run st src toks p N) hev h

theorem lift_optref_hit_ev (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p q : Nat) (t : Spec.PTree Spec.Value) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) (.ok t q))
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt (some t)]) q) x) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) x := by
  simp only [SQ_opt_ref]
  exact eventually_bind hev h

theorem lift_optref_miss_ev (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) .fail)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt none]) p) x) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) x := by
  simp only [SQ_opt_ref]
  exact eventually_bind hev h

theorem optref_error_ev (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) .error) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) .error := by
  simp only [SQ_opt_ref]
  exact eventually_bind hev (eventually_const (fun n => rfl))

theorem optref_none (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    (h : Spec.run (Spec.grammar st) src toks f [] p N = none) :
    SQ st src toks f (.opt (.ref N) :: rest) acc p = none := by
  rw [SQ_opt_ref, h]
  rfl

theorem lift_opttok_hit (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk : Spec.kindAt toks p = some k)
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.opt (some (.tok p))]) (p + 1)) f Q L r) :
    Agree (fun n => SQ st src toks n (.opt (.tok k) :: rest) acc p) f Q L r := by
  simp only [SQ_opt_tok, hk, ↓reduceIte]
  exact h

theorem lift_opttok_miss (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk : Spec.kindAt toks p ≠ some k)
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.opt none]) p) f Q L r) :
    Agree (fun n => SQ st src toks n (.opt (.tok k) :: rest) acc p) f Q L r := by
  simp only [SQ_opt_tok, hk, ↓reduceIte]
  exact h

theorem lift_opttok_hit_ev (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hk : Spec.kindAt toks p = some k)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt (some (.tok p))]) (p + 1)) x) :
    Eventually (fun n => SQ st src toks n (.opt (.tok k) :: rest) acc p) x := by
  simp only [SQ_opt_tok, hk, ↓reduceIte]
  exact h

theorem lift_opttok_miss_ev (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hk : Spec.kindAt toks p ≠ some k)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt none]) p) x) :
    Eventually (fun n => SQ st src toks n (.opt (.tok k) :: rest) acc p) x := by
  simp only [SQ_opt_tok, hk, ↓reduceIte]
  exact h

end

end seedbed_python.parser
