import Proofs.Parser.ForStmtFinish
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def forTail2 : List (Spec.Peg Spec.Rule) :=
  [.tok .Colon, .opt Spec.Peg.never, .ref .block, .opt (.ref .else_block)]

def forTail3 : List (Spec.Peg Spec.Rule) := [.ref .block, .opt (.ref .else_block)]

theorem forTail_eq : forTail = .tok .KwIn :: .cut :: .ref .star_expressions :: forTail2 := rfl

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem forTail2_nocut : ∀ e ∈ (.ref .star_expressions :: forTail2 : List (Spec.Peg Spec.Rule)), e.isCut = false := by
  intro e he
  simp only [forTail2, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem hdr_wrap1 (i : Nat) (pre : List (Spec.PTree Spec.Value)) (tp qe f : Nat) (tv : Spec.Node)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hsa : SpecAns st src toks .star_targets tp (.matched (.node tv) qe))
    (hk : Spec.kindAt toks qe = some .KwIn)
    (h : Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] (qe + 1) .star_expressions).bind
      (kx st src toks i n forTail2 (pre ++ [.val (.node tv), .tok qe, .empty]))) f Q L r) :
    Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] tp .star_targets).bind
      (kx st src toks i n forTail pre)) f Q L r := by
  refine cc_ok st src toks .star_targets tp qe f tv (fun n => kx st src toks i n forTail pre) hsa ?_
  have hF2 : (fun n => kx st src toks i n forTail pre (.ok (.val (.node tv)) qe)) = fun n =>
      (Spec.run (Spec.grammar st) src toks n [] (qe + 1) .star_expressions).bind
        (kx st src toks i n forTail2 (pre ++ [.val (.node tv), .tok qe, .empty])) := by
    funext n
    simp only [kx, forTail_eq]
    rw [SQx_tok]
    simp only [hk, ↓reduceIte]
    rw [SQx_cut' st src toks i n _ forTail2_nocut, SQx_ref]
    simp [List.append_assoc]
  show Agree (fun n => kx st src toks i n forTail pre (.ok (.val (.node tv)) qe)) f Q L r
  rw [hF2]
  exact h

theorem hdr_wrap1_no (i : Nat) (pre : List (Spec.PTree Spec.Value)) (tp qe : Nat) (tv : Spec.Node)
    (hsa : SpecAns st src toks .star_targets tp (.matched (.node tv) qe))
    (hk : Spec.kindAt toks qe ≠ some .KwIn) :
    Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] tp .star_targets).bind
      (kx st src toks i n forTail pre)) .fail :=
  cc_ev st src toks .star_targets tp qe tv _ hsa
    (eventually_const (fun n => by simp [kx, forTail, SQx_tok, hk]))

theorem hdr_wrap2 (i : Nat) (acc : List (Spec.PTree Spec.Value)) (q e2 f : Nat) (iv : Spec.Node)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hsb : SpecAns st src toks .star_expressions q (.matched (.node iv) e2))
    (h : Agree (fun n => SQx st src toks i n forTail2 (acc ++ [.val (.node iv)]) e2) f Q L r) :
    Agree (fun n => (Spec.run (Spec.grammar st) src toks n [] q .star_expressions).bind
      (kx st src toks i n forTail2 acc)) f Q L r :=
  cc_ok st src toks .star_expressions q e2 f iv (fun n => kx st src toks i n forTail2 acc) hsb h

theorem hdr_wrap2_no (i : Nat) (acc : List (Spec.PTree Spec.Value)) (q e2 : Nat) (iv : Spec.Node)
    (hsb : SpecAns st src toks .star_expressions q (.matched (.node iv) e2))
    (hk : Spec.kindAt toks e2 ≠ some .Colon) :
    Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] q .star_expressions).bind
      (kx st src toks i n forTail2 acc)) .fail :=
  cc_ev st src toks .star_expressions q e2 iv _ hsb
    (eventually_const (fun n => by simp [kx, forTail2, SQx_tok, hk]))

theorem hdr_wrap3 (i : Nat) (acc : List (Spec.PTree Spec.Value)) (e2 f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk : Spec.kindAt toks e2 = some .Colon)
    (h : Agree (fun n => SQx st src toks i n forTail3 (acc ++ [.tok e2, .opt none]) (e2 + 1)) f Q L r) :
    Agree (fun n => SQx st src toks i n forTail2 acc e2) f Q L r := by
  have : (fun n => SQx st src toks i n forTail2 acc e2) = fun n =>
      SQx st src toks i n forTail3 (acc ++ [.tok e2, .opt none]) (e2 + 1) := by
    funext n
    simp only [forTail2, forTail3]
    rw [SQx_tok]
    simp only [hk, ↓reduceIte]
    rw [SQx_optnever]
    simp [List.append_assoc]
  rw [this]
  exact h

theorem for_wrap (i : Nat) (pre : List (Spec.PTree Spec.Value)) (ip e1 e2 f : Nat) (tv iv : Spec.Node)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hsa : SpecAns st src toks .star_targets ip (.matched (.node tv) e1))
    (hk1 : Spec.kindAt toks e1 = some .KwIn)
    (hsb : SpecAns st src toks .star_expressions (e1 + 1) (.matched (.node iv) e2))
    (hk2 : Spec.kindAt toks e2 = some .Colon)
    (h : Agree (fun n => SQx st src toks i n forTail3
      ((((pre ++ [.val (.node tv), .tok e1, .empty]) ++ [.val (.node iv)]) ++ [.tok e2, .opt none])) (e2 + 1)) f Q L r) :
    Agree (fun n => SQx st src toks i n (.ref .star_targets :: forTail) pre ip) f Q L r := by
  have hF : (fun n => SQx st src toks i n (.ref .star_targets :: forTail) pre ip) = fun n =>
      (Spec.run (Spec.grammar st) src toks n [] ip .star_targets).bind (kx st src toks i n forTail pre) := by
    funext n
    rw [SQx_ref]
  rw [hF]
  exact hdr_wrap1 st src toks i pre ip e1 f tv hsa hk1
    (hdr_wrap2 st src toks i _ (e1 + 1) e2 f iv hsb (hdr_wrap3 st src toks i _ e2 f hk2 h))

end

end seedbed_python.parser
