import Proofs.Parser.KeywordPattern
import Proofs.Parser.PatPairRules
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def KV (v : Spec.Value) : Prop := v = .none ∨ ∃ nm b, v = .pair (some (.name .Load nm)) b

theorem kwp_action_kv (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (t : Spec.PTree Spec.Value) : KV ((Spec.grammar st).action src toks .keyword_pattern p q t) := by
  simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction]
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  unfold Spec.keywordPatternAction
  split
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl rfl

theorem run_kwp_inv (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n q q' : Nat)
    (t : Spec.PTree Spec.Value)
    (h : Spec.run (Spec.grammar st) src toks n [] q .keyword_pattern = some (.ok t q')) :
    ∃ v, t = .val v ∧ KV v := by
  cases n with
  | zero => simp [Spec.run] at h
  | succ n =>
    rw [chain_run st src toks .keyword_pattern q [] kwpAlt (kwp_not_leftRec st) (kwp_body st) n] at h
    simp only [List.map_nil, chainTo, Option.map_eq_some_iff] at h
    obtain ⟨r, _, hr⟩ := h
    cases r <;> simp [Spec.ruleRes] at hr
    obtain ⟨rfl, _⟩ := hr
    exact ⟨_, rfl, kwp_action_kv st src toks _ _ _⟩

def ItemOk (t : Spec.PTree Spec.Value) : Prop := ∃ v, t = .val v ∧ KV v

theorem iterate_inv (step : Nat → Option (Spec.Res Spec.Value))
    (hstep : ∀ q t q', step q = some (.ok t q') → ItemOk t) :
    ∀ (k p : Nat) (acc : List (Spec.PTree Spec.Value)) (T : Spec.PTree Spec.Value) (e : Nat),
      Spec.iterate step k p acc = some (.ok T e) → (∀ t ∈ acc, ItemOk t) →
      ∃ items, T = .list items ∧ ∀ t ∈ items, ItemOk t
  | 0, p, acc, items, e, h, _ => by simp [Spec.iterate] at h
  | k + 1, p, acc, items, e, h, hacc => by
    simp only [Spec.iterate, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h2⟩ := h
    cases r with
    | ok t q =>
      simp only at h2
      split at h2
      · exact iterate_inv step hstep k q (acc ++ [t]) items e h2 (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hacc x hx
          · rw [List.mem_singleton.mp hx]
            exact hstep p t q hr)
      · simp at h2
        obtain ⟨rfl, _⟩ := h2
        exact ⟨_, rfl, hacc⟩
    | error => simp at h2
    | fail =>
      simp at h2
      obtain ⟨rfl, _⟩ := h2
      exact ⟨_, rfl, hacc⟩
    | cutFail =>
      simp at h2
      obtain ⟨rfl, _⟩ := h2
      exact ⟨_, rfl, hacc⟩

theorem cx_pairs_inv (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n q : Nat)
    (T : Spec.PTree Spec.Value)
    (h : cx st src toks p n (pairsAlt .keyword_pattern) = some (.ok T q)) :
    ∃ items, T = .seq [.list items] ∧ ∀ t ∈ items, ItemOk t := by
  simp only [cx, pairsAlt, elemP, Spec.exec, Spec.execSeq, Spec.seedFor] at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, h2⟩ := h
  rw [Option.bind_eq_some_iff] at hr
  obtain ⟨r0, hr0, hr1⟩ := hr
  cases r0 with
  | ok t0 q0 =>
    simp only at hr1
    cases r with
    | ok tr qr =>
      simp only [Option.some.injEq, Spec.Res.ok.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have hit0 := run_kwp_inv st src toks n p q0 t0 hr0
      have hstep : ∀ q t q', (Spec.afterSep (some (if Spec.kindAt toks q = some token.TokenKind.Comma
          then Spec.Res.ok (Spec.PTree.tok q) (q + 1) else Spec.Res.fail))
          fun q' => Spec.run (Spec.grammar st) src toks n [] q' Spec.Rule.keyword_pattern) = some (.ok t q') →
          ItemOk t := by
        intro q t q' hs
        unfold Spec.afterSep at hs
        split at hs
        · simp only [Option.bind_some] at hs
          exact (run_kwp_inv st src toks n (q + 1) q' t hs)
        · simp at hs
      obtain ⟨items, rfl, hitems⟩ := iterate_inv _ hstep (toks.length + 1) q0 [t0] _ qr hr1 (by
        intro x hx
        rw [List.mem_singleton.mp hx]
        exact hit0)
      exact ⟨items, rfl, hitems⟩
    | error => simp at h2
    | fail => simp at h2
    | cutFail => simp at h2
  | error =>
    simp only [Option.some.injEq] at hr1
    subst hr1
    simp at h2
  | fail =>
    simp only [Option.some.injEq] at hr1
    subst hr1
    simp at h2
  | cutFail =>
    simp only [Option.some.injEq] at hr1
    subst hr1
    simp at h2

theorem pair_keys_names : ∀ (items : List (Spec.PTree Spec.Value)), (∀ t ∈ items, ItemOk t) →
    ∀ k ∈ Spec.pairKeys items, ∃ nm, k = some (.name .Load nm)
  | [], _ => by simp [Spec.pairKeys]
  | t :: rest, h => by
    obtain ⟨v, rfl, hv⟩ := h t (List.mem_cons_self ..)
    have ih := pair_keys_names rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases hv with rfl | ⟨nm, b, rfl⟩
    · simpa [Spec.pairKeys] using ih
    · intro k hk
      simp only [Spec.pairKeys, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact ⟨nm, rfl⟩
      · exact ih k hk

theorem kwps_keys (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p e : Nat)
    (ks : List (Option Spec.Node)) (vs : List Spec.Node)
    (h : SpecAns st src toks .keyword_patterns p (.matched (.pairs ks vs) e)) :
    ∀ k ∈ ks, ∃ nm, k = some (.name .Load nm) := by
  obtain ⟨n0, hn⟩ := h
  have h1 := hn (n0 + 1) (Nat.le_succ _)
  unfold Spec.parseRule at h1
  rw [chain_run st src toks .keyword_patterns p [] (pairsAlt .keyword_pattern) (by
    simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]) rfl n0] at h1
  simp only [List.map_nil, chainTo, Option.map_eq_some_iff] at h1
  obtain ⟨a, ⟨a1, ha1, rfl⟩, hout⟩ := h1
  rw [Option.bind_eq_some_iff] at ha1
  obtain ⟨c, hc, hc2⟩ := ha1
  cases c with
  | ok T q =>
    simp only [chooseNext, Option.some.injEq] at hc2
    subst hc2
    obtain ⟨items, rfl, hitems⟩ := cx_pairs_inv st src toks p n0 q T hc
    simp only [Spec.ruleRes, Spec.Res.outcome, Spec.Outcome.matched.injEq] at hout
    simp only [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction] at hout
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Spec.itemsPatternAction,
      Spec.Value.pairs.injEq] at hout
    obtain ⟨⟨rfl, _⟩, _⟩ := hout
    exact pair_keys_names items hitems
  | _ => simp [chooseNext] at hc2; subst hc2; simp [Spec.ruleRes, Spec.Res.outcome] at hout

end seedbed_python.parser
