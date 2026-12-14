import Proofs.Parser.KwargRules
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem starred_expression_shape (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (n p q : Nat) (v : Spec.Node)
    (h : Spec.run (Spec.grammar st) src toks (n + 1) [] p .starred_expression =
      some (.ok (.val (.node v)) q)) :
    Spec.kindAt toks p = some .Star ∧ Spec.isStarred v = true := by
  rw [chain_run st src toks .starred_expression p [] (preAlt .Star .expression)
    (starred_expression_not_leftRec st) (starred_expression_body st) n] at h
  by_cases hk : Spec.kindAt toks p = some .Star
  · simp only [List.map_nil, chainTo, preAlt_yes st src toks p n .Star .expression hk] at h
    cases hr : Spec.run (Spec.grammar st) src toks n [] (p + 1) .expression with
    | none => simp [hr] at h
    | some r =>
      cases r with
      | ok t q' =>
        cases t with
        | val x =>
          cases x <;>
          simp [hr, tailRes, chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub,
            Spec.Rule.written, Spec.spineAction, Spec.starredExpressionAction] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨hk, rfl⟩
        | _ =>
          simp [hr, tailRes, chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub,
            Spec.Rule.written, Spec.spineAction, Spec.starredExpressionAction] at h
      | fail => simp [hr, tailRes, chooseNext, Spec.ruleRes] at h
      | cutFail => simp [hr, tailRes, chooseNext, Spec.ruleRes] at h
      | error => simp [hr, tailRes, chooseNext, Spec.ruleRes] at h
  · simp [chainTo, preAlt_no st src toks p n .Star .expression hk, chooseNext, Spec.ruleRes] at h


theorem isStarred_not_isKeyword (v : Spec.Node) : Spec.isStarred v = true → Spec.isKeyword v = false := by
  cases v <;> simp [Spec.isStarred, Spec.isKeyword]

theorem isKeyword_not_isStarred (v : Spec.Node) : Spec.isKeyword v = true → Spec.isStarred v = false := by
  cases v <;> simp [Spec.isStarred, Spec.isKeyword]

theorem starred_nostar (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (hk : Spec.kindAt toks p ≠ some .Star) :
    cx st src toks p n (passAlt .starred_expression) = none ∨
      cx st src toks p n (passAlt .starred_expression) = some .fail := by
  rw [passX]
  cases n with
  | zero => left; simp [Spec.run]
  | succ m =>
    right
    rw [chain_run st src toks .starred_expression p [] (preAlt .Star .expression)
      (starred_expression_not_leftRec st) (starred_expression_body st) m]
    simp [chainTo, preAlt_no st src toks p m .Star .expression hk, chooseNext, Spec.ruleRes, tailRes]

theorem passOn_singleton (t : Spec.PTree Spec.Value) (v : Spec.Value) (h : Spec.passOn (.seq [t]) = v)
    (hv : v ≠ .none) : t = .val v := by
  cases t with
  | val x => simp [Spec.passOn] at h; rw [h]
  | _ => simp [Spec.passOn] at h; exact absurd h.symm hv

theorem pass_last_value (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (n p q : Nat) (v : Spec.Node) (K : Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    (G : Spec.Res Spec.Value → Spec.Res Spec.Value)
    (hK : ∀ t q', Option.map G (K (.ok (.seq [t]) q')) = some (.ok (.val (.node v)) q) → t = .val (.node v))
    (hF : Option.map G (K .fail) ≠ some (.ok (.val (.node v)) q))
    (hE : Option.map G (K .error) ≠ some (.ok (.val (.node v)) q))
    (h : Option.map G ((cx st src toks p n (passAlt .starred_expression)).bind K) =
      some (.ok (.val (.node v)) q)) :
    ∃ m q', n = m + 1 ∧ Spec.run (Spec.grammar st) src toks (m + 1) [] p .starred_expression =
      some (.ok (.val (.node v)) q') := by
  cases n with
  | zero => simp [cx, passAlt, Spec.exec, Spec.execSeq, Spec.seedFor, Spec.run] at h
  | succ m =>
    rw [passX] at h
    cases hr : Spec.run (Spec.grammar st) src toks (m + 1) [] p .starred_expression with
    | none => simp [hr] at h
    | some r =>
      cases r with
      | ok t q' =>
        simp only [hr, Option.bind_some, tailRes] at h
        have := hK t q' h
        exact ⟨m, q', rfl, by rw [hr, this]⟩
      | fail => simp only [hr, Option.bind_some, tailRes] at h; exact absurd h hF
      | cutFail => simp only [hr, Option.bind_some, tailRes] at h; exact absurd h hF
      | error => simp only [hr, Option.bind_some, tailRes] at h; exact absurd h hE

theorem kwarg_or_starred_shape (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (n p q : Nat) (v : Spec.Node)
    (h : Spec.run (Spec.grammar st) src toks (n + 1) [] p .kwarg_or_starred =
      some (.ok (.val (.node v)) q)) :
    (Spec.kindAt toks p = some .Star ∧ Spec.isStarred v = true) ∨
      (Spec.kindAt toks p ≠ some .Star ∧ Spec.isKeyword v = true) := by
  rw [chain_run st src toks .kwarg_or_starred p [preAlt2 .Name .Equal .expression] (passAlt .starred_expression)
    (kwarg_or_starred_not_leftRec st) (kwarg_or_starred_body st) n] at h
  have fall : Option.map (Spec.ruleRes (Spec.grammar st) src toks Spec.Rule.kwarg_or_starred p)
      ((cx st src toks p n (passAlt .starred_expression)).bind (chooseNext (0 + 1) (some Spec.Res.fail))) =
      some (Spec.Res.ok (Spec.PTree.val (Spec.Value.node v)) q) →
      (Spec.kindAt toks p = some .Star ∧ Spec.isStarred v = true) ∨
        (Spec.kindAt toks p ≠ some .Star ∧ Spec.isKeyword v = true) := by
    intro h
    by_cases hk : Spec.kindAt toks p = some .Star
    · left
      have hK : ∀ t q', Option.map (Spec.ruleRes (Spec.grammar st) src toks Spec.Rule.kwarg_or_starred p)
          (chooseNext (0 + 1) (some Spec.Res.fail) (.ok (.seq [t]) q')) =
            some (.ok (.val (.node v)) q) → t = .val (.node v) := by
        intro t q' h'
        simp [chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub, Spec.Rule.written,
          Spec.spineAction, Spec.kwargOrStarredAction] at h'
        exact passOn_singleton t _ h'.1 (by simp)
      obtain ⟨m, q', rfl, hr⟩ := pass_last_value st src toks n p q v _
        (Spec.ruleRes (Spec.grammar st) src toks Spec.Rule.kwarg_or_starred p) hK
        (by simp [chooseNext, Spec.ruleRes]) (by simp [chooseNext, Spec.ruleRes]) h
      exact starred_expression_shape st src toks m p q' v hr
    · right
      refine ⟨hk, ?_⟩
      rcases starred_nostar st src toks p n hk with e | e <;> simp [e, chooseNext, Spec.ruleRes] at h
  by_cases h1 : Spec.kindAt toks p = some .Name
  · by_cases h2 : Spec.kindAt toks (p + 1) = some .Equal
    · simp only [List.map_cons, List.map_nil, chainTo, preAlt2_yes st src toks p n .Name .Equal .expression h1 h2] at h
      cases hr : Spec.run (Spec.grammar st) src toks n [] (p + 2) .expression with
      | none => simp [hr] at h
      | some r =>
        cases r with
        | ok t q' =>
          cases t with
          | val x =>
            cases x <;>
            simp [hr, tailRes, chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub,
              Spec.Rule.written, Spec.spineAction, Spec.kwargOrStarredAction] at h
            obtain ⟨rfl, -⟩ := h
            right
            exact ⟨by simp [h1], rfl⟩
          | _ =>
            simp [hr, tailRes, chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub,
              Spec.Rule.written, Spec.spineAction, Spec.kwargOrStarredAction] at h
        | fail =>
          simp only [hr, Option.bind_some, tailRes, chooseNext] at h
          exact fall h
        | cutFail =>
          simp only [hr, Option.bind_some, tailRes, chooseNext] at h
          exact fall h
        | error => simp [hr, tailRes, chooseNext, Spec.ruleRes] at h
    · simp only [List.map_cons, List.map_nil, chainTo, preAlt2_no2 st src toks p n .Name .Equal .expression h1 h2,
        Option.bind_some, chooseNext] at h
      exact fall h
  · simp only [List.map_cons, List.map_nil, chainTo, preAlt2_no1 st src toks p n .Name .Equal .expression h1,
      Option.bind_some, chooseNext] at h
    exact fall h

theorem kwarg_or_double_starred_shape (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (n p q : Nat) (v : Spec.Node)
    (h : Spec.run (Spec.grammar st) src toks (n + 1) [] p .kwarg_or_double_starred =
      some (.ok (.val (.node v)) q)) :
    Spec.kindAt toks p ≠ some .Star ∧ Spec.isKeyword v = true := by
  rw [chain_run st src toks .kwarg_or_double_starred p [preAlt2 .Name .Equal .expression]
    (preAlt .DoubleStar .expression)
    (kwarg_or_double_starred_not_leftRec st) (kwarg_or_double_starred_body st) n] at h
  have fall : Option.map (Spec.ruleRes (Spec.grammar st) src toks Spec.Rule.kwarg_or_double_starred p)
      ((cx st src toks p n (preAlt .DoubleStar .expression)).bind (chooseNext (0 + 1) (some Spec.Res.fail))) =
      some (Spec.Res.ok (Spec.PTree.val (Spec.Value.node v)) q) →
      Spec.kindAt toks p ≠ some .Star ∧ Spec.isKeyword v = true := by
    intro h
    by_cases hk : Spec.kindAt toks p = some .DoubleStar
    · rw [preAlt_yes st src toks p n .DoubleStar .expression hk] at h
      refine ⟨by simp [hk], ?_⟩
      cases hr : Spec.run (Spec.grammar st) src toks n [] (p + 1) .expression with
      | none => simp [hr] at h
      | some r =>
        cases r with
        | ok t q' =>
          cases t with
          | val x =>
            cases x <;>
            simp [hr, tailRes, chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub,
              Spec.Rule.written, Spec.spineAction, Spec.kwargOrDoubleStarredAction] at h
            obtain ⟨rfl, -⟩ := h
            rfl
          | _ =>
            simp [hr, tailRes, chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub,
              Spec.Rule.written, Spec.spineAction, Spec.kwargOrDoubleStarredAction] at h
        | fail => simp [hr, tailRes, chooseNext, Spec.ruleRes] at h
        | cutFail => simp [hr, tailRes, chooseNext, Spec.ruleRes] at h
        | error => simp [hr, tailRes, chooseNext, Spec.ruleRes] at h
    · simp [preAlt_no st src toks p n .DoubleStar .expression hk, chooseNext, Spec.ruleRes] at h
  by_cases h1 : Spec.kindAt toks p = some .Name
  · by_cases h2 : Spec.kindAt toks (p + 1) = some .Equal
    · simp only [List.map_cons, List.map_nil, chainTo, preAlt2_yes st src toks p n .Name .Equal .expression h1 h2] at h
      cases hr : Spec.run (Spec.grammar st) src toks n [] (p + 2) .expression with
      | none => simp [hr] at h
      | some r =>
        cases r with
        | ok t q' =>
          cases t with
          | val x =>
            cases x <;>
            simp [hr, tailRes, chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub,
              Spec.Rule.written, Spec.spineAction, Spec.kwargOrDoubleStarredAction] at h
            obtain ⟨rfl, -⟩ := h
            exact ⟨by simp [h1], rfl⟩
          | _ =>
            simp [hr, tailRes, chooseNext, Spec.ruleRes, grammar_action, Spec.Rule.isStub,
              Spec.Rule.written, Spec.spineAction, Spec.kwargOrDoubleStarredAction] at h
        | fail =>
          simp only [hr, Option.bind_some, tailRes, chooseNext] at h
          exact fall h
        | cutFail =>
          simp only [hr, Option.bind_some, tailRes, chooseNext] at h
          exact fall h
        | error => simp [hr, tailRes, chooseNext, Spec.ruleRes] at h
    · simp only [List.map_cons, List.map_nil, chainTo, preAlt2_no2 st src toks p n .Name .Equal .expression h1 h2,
        Option.bind_some, chooseNext] at h
      exact fall h
  · simp only [List.map_cons, List.map_nil, chainTo, preAlt2_no1 st src toks p n .Name .Equal .expression h1,
      Option.bind_some, chooseNext] at h
    exact fall h

end seedbed_python.parser
