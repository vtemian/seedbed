import Proofs.Parser.Repeat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def optK (acc : List (Spec.PTree Spec.Value)) (q : Nat) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q' => some (.ok (.seq (acc ++ [.opt (some t)])) q')
  | .fail => some (.ok (.seq (acc ++ [.opt none])) q)
  | .cutFail => some (.ok (.seq (acc ++ [.opt none])) q)
  | .error => some .error

theorem sq_opt (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (N : Spec.Rule) (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st src toks n [.opt (preAlt k N)] acc q = (cx st src toks q n (preAlt k N)).bind (optK acc q) := by
  simp only [SQ, Spec.execSeq, Spec.exec, cx]
  cases hx : Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] (preAlt k N) q with
  | none => rfl
  | some res => cases res <;> simp [optK, Spec.optRes]

theorem opt_fail (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : Eventually (fun n => cx st src toks q n (preAlt k N)) .fail) :
    Eventually (fun n => SQ st src toks n [.opt (preAlt k N)] acc q) (.ok (.seq (acc ++ [.opt none])) q) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  have h1 := hn n hn'
  beta_reduce at h1
  rw [sq_opt, h1]
  rfl

theorem opt_hit (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (q q' : Nat) (t : Spec.PTree Spec.Value)
    (h : Eventually (fun n => cx st src toks q n (preAlt k N)) (.ok t q')) :
    Eventually (fun n => SQ st src toks n [.opt (preAlt k N)] acc q)
      (.ok (.seq (acc ++ [.opt (some t)])) q') := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  have h1 := hn n hn'
  beta_reduce at h1
  rw [sq_opt, h1]
  rfl

theorem opt_error (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : Eventually (fun n => cx st src toks q n (preAlt k N)) .error) :
    Eventually (fun n => SQ st src toks n [.opt (preAlt k N)] acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  have h1 := hn n hn'
  beta_reduce at h1
  rw [sq_opt, h1]
  rfl

theorem opt_none (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (N : Spec.Rule) (acc : List (Spec.PTree Spec.Value)) (q f : Nat)
    (h : cx st src toks q f (preAlt k N) = none) :
    SQ st src toks f [.opt (preAlt k N)] acc q = none := by
  rw [sq_opt, h]
  rfl

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem lift_tok (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk : Spec.kindAt toks p = some k)
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.tok p]) (p + 1)) f Q L r) :
    Agree (fun n => SQ st src toks n (.tok k :: rest) acc p) f Q L r := by
  simp only [SQ_tok, hk, ↓reduceIte]
  exact h

theorem lift_tok_ev (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hk : Spec.kindAt toks p = some k)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.tok p]) (p + 1)) x) :
    Eventually (fun n => SQ st src toks n (.tok k :: rest) acc p) x := by
  simp only [SQ_tok, hk, ↓reduceIte]
  exact h

end

end seedbed_python.parser
