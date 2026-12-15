import Proofs.Parser.DefinitionClassCore
import Proofs.Parser.DecoratorsRule
import Proofs.Parser.CompoundAlt
import Proofs.Parser.CompGenexp
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem class_action_node (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (t : Spec.PTree Spec.Value) (n : Spec.Node)
    (h : Spec.pythonGrammar.action src toks .class_def_raw p q (.alt 0 t) = .node n) :
    decOf [] n = n ∧ ∀ ds, Spec.withDecorators ds n = .node (decOf ds n) := by
  have h' : Spec.classDefRawAction toks (Spec.extra toks p q) (.alt 0 t) = .node n := by
    simpa [grammar_action, Spec.Rule.body, Spec.spineAction] using h
  unfold Spec.classDefRawAction at h'
  split at h'
  · split at h'
    · injection h' with h'
      subst h'
      exact ⟨rfl, fun ds => rfl⟩
    · cases h'
  · cases h'

section
variable (src : List Nat) (toks : List Spec.Tok) (p : Nat)

theorem class_raw_ev_ok (e : Nat) (t : Spec.PTree Spec.Value) (n : Spec.Node)
    (h : Eventually (fun m => cx src toks p m classAlt) (.ok t e))
    (ha : Spec.pythonGrammar.action src toks .class_def_raw p e (.alt 0 t) = .node n) :
    Eventually (fun m => Spec.run Spec.pythonGrammar src toks m [] p .class_def_raw)
      (.ok (.val (.node n)) e) := by
  obtain ⟨n0, hn⟩ := h
  refine ⟨n0 + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
  beta_reduce
  rw [chain_run src toks .class_def_raw p [] classAlt (class_not_leftRec) (class_body) m']
  simp [chainTo, hn m' hm', chooseNext, Spec.ruleRes, ha]

theorem class_raw_ev_fail
    (h : Eventually (fun m => cx src toks p m classAlt) .fail) :
    Eventually (fun m => Spec.run Spec.pythonGrammar src toks m [] p .class_def_raw) .fail := by
  obtain ⟨n0, hn⟩ := h
  refine ⟨n0 + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
  beta_reduce
  rw [chain_run src toks .class_def_raw p [] classAlt (class_not_leftRec) (class_body) m']
  simp [chainTo, hn m' hm', chooseNext, Spec.ruleRes]

theorem class_raw_ev_err
    (h : Eventually (fun m => cx src toks p m classAlt) .error) :
    Eventually (fun m => Spec.run Spec.pythonGrammar src toks m [] p .class_def_raw) .error := by
  obtain ⟨n0, hn⟩ := h
  refine ⟨n0 + 1, fun m hm => ?_⟩
  obtain ⟨m', rfl, hm'⟩ := succ_of_le hm
  beta_reduce
  rw [chain_run src toks .class_def_raw p [] classAlt (class_not_leftRec) (class_body) m']
  simp [chainTo, hn m' hm', chooseNext, Spec.ruleRes]

theorem class_raw_none (f : Nat) (h : cx src toks p f classAlt = none) :
    Spec.run Spec.pythonGrammar src toks f [] p .class_def_raw = none := by
  cases f with
  | zero => simp [Spec.run]
  | succ m =>
    rw [chain_run src toks .class_def_raw p [] classAlt (class_not_leftRec) (class_body) m]
    have hm : cx src toks p m classAlt = none := by
      cases hc : cx src toks p m classAlt with
      | none => rfl
      | some x =>
        have := cx_mono src toks p classAlt m (m + 1) (by scalar_tac) x hc
        beta_reduce at this
        rw [h] at this
        cases this
    simp [chainTo, hm]

theorem class_raw_fail_at (hk : Spec.kindAt toks p ≠ some .KwClass) :
    Eventually (fun m => Spec.run Spec.pythonGrammar src toks m [] p .class_def_raw) .fail :=
  class_raw_ev_fail src toks p (eventually_const (fun n => by simp [classAlt, cx_seq, SQ_tok, hk]))

end

theorem dec_fail_of_no_at (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (pos n : Nat) (acc : List (Spec.PTree Spec.Value))
    (hk : Spec.kindAt (specToks toks) pos ≠ some .At) :
    SQ (specSrc src) (specToks toks) n [.plus decItem] acc pos = some .fail := by
  rw [sq_plus_dec]
  simp [Spec.iterate, StepD, decItem, cx_seq, SQ_tok, hk, Spec.plusRes, plusK]

theorem decorators_at (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (pos q : Nat) (v : Spec.Value)
    (h : SpecAns (specSrc src) (specToks toks) .decorators pos (.matched v q)) :
    Spec.kindAt (specToks toks) pos = some .At := by
  by_contra hk
  obtain ⟨n0, hn⟩ := h
  have e := run_of_parseRule (hn (n0 + 1) (by scalar_tac))
  rw [chain_run _ _ .decorators pos [] decoratorsAlt (decorators_not_leftRec)
    (decorators_body) n0] at e
  have hf : cx (specSrc src) (specToks toks) pos n0 decoratorsAlt = some .fail := by
    simp only [decoratorsAlt, cx_seq]
    exact dec_fail_of_no_at src toks pos n0 [] hk
  simp [chainTo, hf, chooseNext, Spec.ruleRes, resOf] at e

end seedbed_python.parser
