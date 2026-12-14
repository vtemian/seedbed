import Proofs.Parser.Bridge
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem file_run_succ (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat) :
    Spec.run (Spec.grammar st) src toks (n + 1) [] 0 .file =
      (Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) []
        (Spec.Body.file) 0).map (Spec.ruleRes (Spec.grammar st) src toks .file 0) := by
  rw [Spec.run_succ]
  rfl

theorem file_matched_module (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (v : Spec.Node) (q : Nat)
    (h : Spec.parseRule (Spec.grammar st) src toks n .file 0 = some (.matched (.node v) q)) :
    ∃ ns, v = .module ns := by
  cases n with
  | zero => simp [Spec.parseRule, Spec.run] at h
  | succ n =>
    unfold Spec.parseRule at h
    rw [file_run_succ] at h
    cases hx : Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] Spec.Body.file 0 with
    | none => rw [hx] at h; simp at h
    | some res =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      cases res with
      | ok t q' =>
        simp only [Spec.ruleRes, Spec.Res.outcome] at h
        have e : (Spec.grammar st).action src toks .file 0 q' t = .node v := by
          simp only [Spec.Outcome.matched.injEq] at h
          exact h.1
        simp only [Spec.grammar] at e
        have : Spec.Rule.isStub .file = false := by decide
        rw [this] at e
        simp only [Bool.false_eq_true, ↓reduceIte, Spec.spineAction] at e
        unfold Spec.fileAction at e
        split at e <;> first | exact ⟨_, (Spec.Value.node.inj e).symm⟩ | cases e
      | error => simp [Spec.ruleRes, Spec.Res.outcome] at h
      | fail => simp [Spec.ruleRes, Spec.Res.outcome] at h
      | cutFail => simp [Spec.ruleRes, Spec.Res.outcome] at h

theorem statements_none_file_none (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (h : Spec.parseRule (Spec.grammar st) src toks n .statements 0 = none) :
    Spec.parseRule (Spec.grammar st) src toks n .file 0 = none := by
  cases n with
  | zero => simp [Spec.parseRule, Spec.run]
  | succ k =>
    cases hf : Spec.parseRule (Spec.grammar st) src toks (k + 1) .file 0 with
    | none => rfl
    | some o =>
      exfalso
      unfold Spec.parseRule at hf
      rw [file_run_succ] at hf
      cases hr : Spec.run (Spec.grammar st) src toks k [] 0 .statements with
      | some x =>
        have := Spec.run_mono src toks (Spec.grammar st) (Nat.le_succ k) hr
        unfold Spec.parseRule at h
        rw [this] at h
        simp at h
      | none =>
        have hx : Spec.exec src toks (Spec.run (Spec.grammar st) src toks k []) []
            Spec.Body.file 0 = none := by
          simp [Spec.Body.file, Spec.Body.rule, Spec.exec, Spec.execChoice, Spec.execSeq,
            Spec.seedFor, hr]
        rw [hx] at hf
        simp at hf

end seedbed_python.parser
