import Proofs.Parser.DelCtx
import Proofs.Parser.DelTargets
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section

variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem del_run_ok (R : Spec.Rule) (hl : (Spec.grammar st).leftRec R = false)
    (hd : (Spec.grammar st).leader R = none) (n p q : Nat) (t : Spec.PTree Spec.Value)
    (h : Spec.run (Spec.grammar st) src toks (n + 1) [] p R = some (.ok t q)) :
    ∃ T, t = .val ((Spec.grammar st).action src toks R p q T) ∧
      Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] ((Spec.grammar st).body R) p =
        some (.ok T q) := by
  rw [Spec.run_succ] at h
  simp only [hl, Spec.Grammar.keep, hd, Bool.false_eq_true, ↓reduceIte] at h
  cases hx : Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) []
      ((Spec.grammar st).body R) p with
  | none => simp [hx] at h
  | some r =>
    cases r with
    | ok T q' =>
      simp only [hx, Option.map_some, Option.some.injEq, Spec.ruleRes, Spec.Res.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨T, rfl, rfl⟩
    | fail => simp [hx, Spec.ruleRes] at h
    | cutFail => simp [hx, Spec.ruleRes] at h
    | error => simp [hx, Spec.ruleRes] at h

theorem del_leftRec_t_atom : (Spec.grammar st).leftRec .del_t_atom = false := del_t_atom_not_leftRec st
theorem del_leftRec_target : (Spec.grammar st).leftRec .del_target = false := del_target_not_leftRec st
theorem del_leftRec_targets : (Spec.grammar st).leftRec .del_targets = false := del_targets_not_leftRec st

theorem del_leader_t_atom : (Spec.grammar st).leader .del_t_atom = none := by
  simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader]
theorem del_leader_target : (Spec.grammar st).leader .del_target = none := by
  simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader]
theorem del_leader_targets : (Spec.grammar st).leader .del_targets = none := by
  simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader]


def DelCall (n : Nat) : Prop :=
  ∀ (N : Spec.Rule) (p : Nat) (t : Spec.PTree Spec.Value) (q : Nat),
    (N = .del_target ∨ N = .del_t_atom ∨ N = .del_targets) →
    Spec.run (Spec.grammar st) src toks n [] p N = some (.ok t q) → ∃ x, t = .val x ∧ DelV x

theorem exec_tok_ok (k : token.TokenKind) (p : Nat) (t : Spec.PTree Spec.Value) (q : Nat)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value))
    (h : Spec.exec src toks call [] (.tok k) p = some (.ok t q)) :
    t = .tok p ∧ q = p + 1 := by
  simp only [Spec.exec] at h
  split at h
  · simp only [Option.some.injEq, Spec.Res.ok.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · simp at h

theorem exec_ref_ok (N : Spec.Rule) (p : Nat) (t : Spec.PTree Spec.Value) (q : Nat)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value))
    (h : Spec.exec src toks call [] (.ref N) p = some (.ok t q)) : call p N = some (.ok t q) := by
  simpa [Spec.exec, Spec.seedFor] using h

theorem inv_t_atom (n : Nat) (hc : DelCall st src toks n) (p q : Nat) (v : Spec.Value)
    (h : Spec.run (Spec.grammar st) src toks (n + 1) [] p .del_t_atom = some (.ok (.val v) q)) :
    DelV v := by
  obtain ⟨T, hv, hex⟩ := del_run_ok st src toks .del_t_atom (del_leftRec_t_atom st) (del_leader_t_atom st)
    n p q _ h
  have hv' : v = (Spec.grammar st).action src toks .del_t_atom p q T := by injection hv
  rw [del_t_atom_body] at hex
  simp only [Spec.exec] at hex
  obtain ⟨j, a, t, hj, hT, ha⟩ := execChoice_ok src toks _ [] _ 0 p T q hex
  subst hT
  rcases j with _ | _ | _ | _ | j
  · simp at hj
    subst hj
    simp only [Spec.exec] at ha
    obtain ⟨t1, q1, h1, h2⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := exec_tok_ok src toks _ _ _ _ _ h1
    obtain ⟨rfl, rfl⟩ := execSeq_nil_ok src toks _ [] _ _ _ _ _ h2
    rw [hv']
    simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.delTAtomAction, DelV,
      DelOk.name]
  · simp at hj
    subst hj
    simp only [Spec.exec] at ha
    obtain ⟨t1, q1, h1, h2⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := exec_tok_ok src toks _ _ _ _ _ h1
    obtain ⟨t2, q2, h3, h4⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ h2
    obtain ⟨x, rfl, hx⟩ := hc .del_target _ _ _ (Or.inl rfl) (exec_ref_ok src toks _ _ _ _ _ h3)
    obtain ⟨t3, q3, h5, h6⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ h4
    obtain ⟨rfl, rfl⟩ := exec_tok_ok src toks _ _ _ _ _ h5
    obtain ⟨rfl, rfl⟩ := execSeq_nil_ok src toks _ [] _ _ _ _ _ h6
    rw [hv']
    cases x <;> simp_all [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.delTAtomAction, DelV]
  · simp at hj
    subst hj
    simp only [delTupleAlt, Spec.exec] at ha
    obtain ⟨t1, q1, h1, h2⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := exec_tok_ok src toks _ _ _ _ _ h1
    obtain ⟨t2, q2, h3, h4⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ h2
    obtain ⟨t3, q3, h5, h6⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ h4
    obtain ⟨rfl, rfl⟩ := exec_tok_ok src toks _ _ _ _ _ h5
    obtain ⟨rfl, rfl⟩ := execSeq_nil_ok src toks _ [] _ _ _ _ _ h6
    rw [hv']
    rcases exec_opt_ok src toks _ [] _ _ _ _ h3 with ⟨t', q', hr, rfl⟩ | rfl
    · obtain ⟨x, rfl, hx⟩ := hc .del_targets _ _ _ (Or.inr (Or.inr rfl)) (exec_ref_ok src toks _ _ _ _ _ hr)
      cases x <;> simp_all [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.delTAtomAction, DelV, DelOk.tuple]
    · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.delTAtomAction, DelV, DelOk.tuple]
  · simp at hj
    subst hj
    simp only [delListAlt, Spec.exec] at ha
    obtain ⟨t1, q1, h1, h2⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ ha
    obtain ⟨rfl, rfl⟩ := exec_tok_ok src toks _ _ _ _ _ h1
    obtain ⟨t2, q2, h3, h4⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ h2
    obtain ⟨t3, q3, h5, h6⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ h4
    obtain ⟨rfl, rfl⟩ := exec_tok_ok src toks _ _ _ _ _ h5
    obtain ⟨rfl, rfl⟩ := execSeq_nil_ok src toks _ [] _ _ _ _ _ h6
    rw [hv']
    rcases exec_opt_ok src toks _ [] _ _ _ _ h3 with ⟨t', q', hr, rfl⟩ | rfl
    · obtain ⟨x, rfl, hx⟩ := hc .del_targets _ _ _ (Or.inr (Or.inr rfl)) (exec_ref_ok src toks _ _ _ _ _ hr)
      cases x <;> simp_all [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.delTAtomAction, DelV, DelOk.list]
    · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
        Spec.delTAtomAction, DelV, DelOk.list]
  · simp at hj

theorem attrSub_delV (tk : List Spec.Tok) (sp : Spec.Span) (t : Spec.PTree Spec.Value) :
    DelV (Spec.attributeSubscriptAction tk sp .Del t) := by
  unfold Spec.attributeSubscriptAction
  split <;> simp [DelV, DelOk.attribute, DelOk.subscript]

theorem nodesOf_delOk : ∀ L : List (Spec.PTree Spec.Value),
    (∀ x ∈ L, ∀ a, x = .val (.node a) → DelOk a) → ∀ a ∈ Spec.nodesOf L, DelOk a
  | [], _, a, ha => by simp [Spec.nodesOf] at ha
  | x :: rest, h, a, ha => by
    have hrest := nodesOf_delOk rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self)
    cases x <;> (try cases ‹Spec.Value›) <;> simp_all [Spec.nodesOf]
    rcases ha with rfl | ha
    · exact hx
    · exact hrest a ha

theorem inv_target (n : Nat) (hc : DelCall st src toks n) (p q : Nat) (v : Spec.Value)
    (h : Spec.run (Spec.grammar st) src toks (n + 1) [] p .del_target = some (.ok (.val v) q)) :
    DelV v := by
  obtain ⟨T, hv, hex⟩ := del_run_ok st src toks .del_target (del_leftRec_target st) (del_leader_target st)
    n p q _ h
  have hv' : v = (Spec.grammar st).action src toks .del_target p q T := by injection hv
  rw [del_target_body] at hex
  simp only [Spec.exec] at hex
  obtain ⟨j, a, t, hj, hT, ha⟩ := execChoice_ok src toks _ [] _ 0 p T q hex
  subst hT
  rcases j with _ | _ | _ | j
  · rw [hv']
    simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.delTargetAction]
    exact attrSub_delV _ _ _
  · rw [hv']
    simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.delTargetAction]
    exact attrSub_delV _ _ _
  · simp at hj
    subst hj
    simp only [passAlt, Spec.exec] at ha
    obtain ⟨t1, q1, h1, h2⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ ha
    obtain ⟨x, rfl, hx⟩ := hc .del_t_atom _ _ _ (Or.inr (Or.inl rfl)) (exec_ref_ok src toks _ _ _ _ _ h1)
    obtain ⟨rfl, rfl⟩ := execSeq_nil_ok src toks _ [] _ _ _ _ _ h2
    rw [hv']
    simpa [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.delTargetAction,
      Spec.passOn] using hx
  · simp at hj

theorem inv_targets (n : Nat) (hc : DelCall st src toks n) (p q : Nat) (v : Spec.Value)
    (h : Spec.run (Spec.grammar st) src toks (n + 1) [] p .del_targets = some (.ok (.val v) q)) :
    DelV v := by
  obtain ⟨T, hv, hex⟩ := del_run_ok st src toks .del_targets (del_leftRec_targets st) (del_leader_targets st)
    n p q _ h
  have hv' : v = (Spec.grammar st).action src toks .del_targets p q T := by injection hv
  rw [del_targets_body] at hex
  simp only [Spec.exec] at hex
  obtain ⟨j, a, t, hj, hT, ha⟩ := execChoice_ok src toks _ [] _ 0 p T q hex
  subst hT
  rcases j with _ | j
  · simp at hj
    subst hj
    simp only [delTargetsAlt, Spec.exec] at ha
    obtain ⟨t1, q1, h1, h2⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ ha
    obtain ⟨t2, q2, h3, h4⟩ := execSeq_cons_ok src toks _ [] _ _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := execSeq_nil_ok src toks _ [] _ _ _ _ _ h4
    obtain ⟨L, rfl, hL⟩ := gather_inv src toks _ [] (fun x => ∀ a, x = .val (.node a) → DelOk a) _ _ _ _ _
      (fun p' t' q' he => by
        obtain ⟨x, rfl, hx⟩ := hc .del_target _ _ _ (Or.inl rfl) (exec_ref_ok src toks _ _ _ _ _ he)
        intro a ha
        injection ha with ha
        subst ha
        exact hx) h1
    rw [hv']
    cases t2 <;> simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
      Spec.starTargetsListSeqAction, DelV]
    exact nodesOf_delOk L hL
  · simp at hj

end

theorem delCall_all (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat) :
    DelCall st src toks n := by
  induction n with
  | zero => intro N p t q _ h; simp [Spec.run] at h
  | succ n ih =>
    intro N p t q hN h
    rcases hN with rfl | rfl | rfl
    · obtain ⟨T, hv, -⟩ := del_run_ok st src toks .del_target (del_leftRec_target st) (del_leader_target st)
        n p q t h
      subst hv
      exact ⟨_, rfl, inv_target st src toks n ih p q _ h⟩
    · obtain ⟨T, hv, -⟩ := del_run_ok st src toks .del_t_atom (del_leftRec_t_atom st) (del_leader_t_atom st)
        n p q t h
      subst hv
      exact ⟨_, rfl, inv_t_atom st src toks n ih p q _ h⟩
    · obtain ⟨T, hv, -⟩ := del_run_ok st src toks .del_targets (del_leftRec_targets st) (del_leader_targets st)
        n p q t h
      subst hv
      exact ⟨_, rfl, inv_targets st src toks n ih p q _ h⟩

theorem del_target_value_del (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n p q : Nat)
    (v : Spec.Node)
    (h : Spec.run (Spec.grammar st) src toks n [] p .del_target = some (.ok (.val (.node v)) q)) :
    DelOk v := by
  obtain ⟨x, hx, hd⟩ := delCall_all st src toks n .del_target p _ q (Or.inl rfl) h
  injection hx with hx
  subst hx
  exact hd

theorem del_t_atom_value_del (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n p q : Nat)
    (v : Spec.Node)
    (h : Spec.run (Spec.grammar st) src toks n [] p .del_t_atom = some (.ok (.val (.node v)) q)) :
    DelOk v := by
  obtain ⟨x, hx, hd⟩ := delCall_all st src toks n .del_t_atom p _ q (Or.inr (Or.inl rfl)) h
  injection hx with hx
  subst hx
  exact hd

theorem del_targets_value_del (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n p q : Nat)
    (vs : List Spec.Node)
    (h : Spec.run (Spec.grammar st) src toks n [] p .del_targets = some (.ok (.val (.nodes vs)) q)) :
    ∀ v ∈ vs, DelOk v := by
  obtain ⟨x, hx, hd⟩ := delCall_all st src toks n .del_targets p _ q (Or.inr (Or.inr rfl)) h
  injection hx with hx
  subst hx
  exact hd

end seedbed_python.parser
