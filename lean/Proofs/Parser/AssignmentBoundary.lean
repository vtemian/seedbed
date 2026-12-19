import Proofs.Grammar

namespace seedbed_python.parser.AssignmentBoundary
open Spec

def marker (chain : Bool) : token.TokenKind → Bool
  | .Equal => true
  | .Colon | .PlusEqual | .MinEqual | .StarEqual | .SlashEqual | .PercentEqual
  | .AmperEqual | .VbarEqual | .CircumflexEqual | .LeftShiftEqual | .RightShiftEqual
  | .DoubleStarEqual | .DoubleSlashEqual | .AtEqual => !chain
  | _ => false

def Clear (chain : Bool) (toks : List Tok) (p : Nat) : Prop :=
  ∃ stop, kindAt toks stop = some .Newline ∧ p ≤ stop ∧
    ∀ q, p ≤ q → q ≤ stop → ∀ k, kindAt toks q = some k → marker chain k = false

def localRule : Rule → Bool
  | .annotated_rhs | .args | .arguments | .assignment | .assignment_expression
  | .atom | .augassign | .await_primary | .bitwise_and | .bitwise_or
  | .bitwise_xor | .compare_op_bitwise_or_pair | .comparison | .conjunction | .default
  | .dict | .dictcomp | .disjunction | .double_starred_kvpair | .double_starred_kvpairs
  | .eq_bitwise_or | .expression | .factor | .for_if_clause | .for_if_clauses
  | .fstring | .fstring_conversion | .fstring_format_spec | .fstring_full_format_spec | .fstring_middle
  | .fstring_replacement_field | .genexp | .group | .gt_bitwise_or | .gte_bitwise_or
  | .in_bitwise_or | .inversion | .is_bitwise_or | .isnot_bitwise_or | .kvpair
  | .kwarg_or_double_starred | .kwarg_or_starred | .kwargs | .lambda_kwds | .lambda_param
  | .lambda_param_maybe_default | .lambda_param_no_default | .lambda_param_with_default | .lambda_parameters | .lambda_params
  | .lambda_slash_no_default | .lambda_slash_with_default | .lambda_star_etc | .lambdef | .list
  | .listcomp | .lt_bitwise_or | .lte_bitwise_or | .named_expression | .noteq_bitwise_or
  | .notin_bitwise_or | .power | .primary | .set | .setcomp
  | .shift_expr | .single_subscript_attribute_target | .single_target | .slice | .slices
  | .star_atom | .star_expression | .star_expressions | .star_named_expression | .star_named_expressions
  | .star_target | .star_targets | .star_targets_list_seq | .star_targets_tuple_seq | .starred_expression
  | .string | .strings | .sum | .t_lookahead | .t_primary
  | .target_with_star_atom | .term | .tstring | .tstring_format_spec | .tstring_format_spec_replacement_field
  | .tstring_full_format_spec | .tstring_middle | .tstring_replacement_field | .tuple | .yield_expr => true
  | _ => false

def needs (chain : Bool) : Rule → Bool
  | .assignment | .augassign => !chain
  | _ => false

abbrev E := Peg Rule
abbrev R := Res Value
abbrev S := Seeds Rule Value

mutual

def safe : E → Bool
  | .tok k => decide (k ≠ .Newline)
  | .ref r => localRule r
  | .cut => true
  | .seq es | .choice es => allSafe es
  | .opt a | .plus a | .star a | .ahead a | .notAhead a => safe a
  | .gather a b => safe a && safe b
  | _ => false

def allSafe : List E → Bool
  | [] => true
  | e :: tail => safe e && allSafe tail

end

mutual

def needsMarker (chain : Bool) : E → Bool
  | .tok k => marker chain k
  | .ref r => needs chain r
  | .seq es => anyNeed chain es
  | .choice es => allNeed chain es
  | .plus a => needsMarker chain a
  | _ => false

def anyNeed (chain : Bool) : List E → Bool
  | [] => false
  | e :: tail => needsMarker chain e || anyNeed chain tail

def allNeed (chain : Bool) : List E → Bool
  | [] => true
  | e :: tail => needsMarker chain e && allNeed chain tail

end

theorem checked (r : Rule) (hr : localRule r = true) : safe (pythonGrammar.body r) = true := by
  cases r <;> first | contradiction | rfl

theorem requires_marker (chain : Bool) (r : Rule) (hr : needs chain r = true) :
    needsMarker chain (pythonGrammar.body r) = true := by
  cases r <;> first | contradiction | (cases chain <;> first | contradiction | rfl)

section
variable {lo hi : Nat}
abbrev Inside (lo hi p : Nat) := lo ≤ p ∧ p ≤ hi

def Good (lo hi : Nat) (b : Bool) : Option R → Prop
  | some (.ok _ q) => Inside lo hi q ∧ b = false
  | some .error => False
  | _ => True

theorem weaker {a b : Bool} {v : Option R} (h : Good lo hi a v)
    (he : b = true → a = true) : Good lo hi b v := by
  match v with
  | some (.ok t q) =>
    refine ⟨h.1, ?_⟩
    cases b
    · rfl
    · exact False.elim (Bool.false_ne_true (h.2.symm.trans (he rfl)))
  | some .error => exact h
  | some .fail | some .cutFail | none => trivial

theorem iter {f : Nat → Option R} (hf : ∀ p, Inside lo hi p → Good lo hi false (f p))
    (n p : Nat) (hp : Inside lo hi p) (acc : List (PTree Value)) :
    Good lo hi false (iterate f n p acc) := by
  induction n generalizing p acc with
  | zero => trivial
  | succ n ih =>
    rw [iterate]
    have h := hf p hp
    cases hx : f p with
    | none => trivial
    | some r =>
      rw [hx] at h
      cases r with
      | error => exact h
      | ok t q =>
        simp only [Option.bind_some]
        split
        · exact ih _ h.1 _
        · exact ⟨hp, rfl⟩
      | _ => exact ⟨hp, rfl⟩

end

section
variable {chain : Bool} (lo hi : Nat) (src : List Nat) (toks : List Tok)

def Valid (chain : Bool) (lo hi : Nat) (seeds : S) : Prop :=
  ∀ s ∈ seeds, Good lo hi (needs chain s.1) (some s.2.2)

theorem ref_safe (seeds : S) (hs : Valid chain lo hi seeds) (p : Nat) (r : Rule) :
    Good lo hi (needs chain r) (seedFor seeds r p) := by
  induction seeds with
  | nil => trivial
  | cons s t ih =>
    rcases s with ⟨a, i, v⟩
    rw [seedFor]
    split
    · rename_i h
      rw [← h.1]
      exact hs _ (List.mem_cons_self ..)
    · exact ih (fun x he => hs x (List.mem_cons_of_mem _ he))

variable (call : Nat → Rule → Option R) (seeds : S)

mutual

theorem exec_safe
    (hx : kindAt toks hi = some .Newline)
    (hm : ∀ q, lo ≤ q → q ≤ hi → ∀ k, kindAt toks q = some k → marker chain k = false)
    (hc : ∀ p, Inside lo hi p → ∀ r, localRule r = true → Good lo hi (needs chain r) (call p r))
    (hs : Valid chain lo hi seeds)
    (e : E) (he : safe e = true) (p : Nat) (hp : Inside lo hi p) :
    Good lo hi (needsMarker chain e) (exec src toks call seeds e p) := by
  cases e with
  | tok k =>
    rw [exec]
    split
    · rename_i h
      have hne : p ≠ hi := by
        intro eq
        rw [eq, hx] at h
        have hn : k ≠ .Newline := of_decide_eq_true he
        exact hn (Option.some.inj h).symm
      exact ⟨⟨Nat.le.step hp.1, Nat.lt_of_le_of_ne hp.2 hne⟩, hm p hp.1 hp.2 k h⟩
    · trivial
  | ref r =>
    rw [exec]
    have h := ref_safe lo hi seeds hs p r
    cases heq : seedFor seeds r p with
    | none => exact hc p hp r he
    | some v => rw [heq] at h; exact h
  | cut => exact ⟨hp, rfl⟩
  | seq es => rw [exec]; exact seq_safe hx hm hc hs es he false [] p hp
  | choice es => rw [exec]; exact choice_safe hx hm hc hs es he 0 p hp
  | opt a | ahead a | notAhead a =>
    have h := exec_safe hx hm hc hs a he p hp
    rw [exec]
    cases heq : exec src toks call seeds a p with
    | none => trivial
    | some r =>
      rw [heq] at h
      cases r with
      | error => exact h
      | ok t q => first | exact ⟨hp, rfl⟩ | exact ⟨h.1, rfl⟩ | trivial
      | _ => first | exact ⟨hp, rfl⟩ | trivial
  | star a =>
    rw [exec]
    exact iter (fun q hq => weaker (exec_safe hx hm hc hs a he q hq) (by intro h; contradiction)) _ _ hp _
  | plus a =>
    rw [exec]
    have h := exec_safe hx hm hc hs a he p hp
    cases heq : needsMarker chain a with
    | true =>
      rw [iterate]
      cases ha : exec src toks call seeds a p with
      | none => trivial
      | some r =>
        rw [ha, heq] at h
        cases r with
        | error => contradiction
        | ok _ _ => exact False.elim (Bool.false_ne_true h.2.symm)
        | _ => trivial
    | false =>
      have hi' := iter (fun q hq => weaker (exec_safe hx hm hc hs a he q hq) (by intro h; contradiction))
        (toks.length + 1) p hp []
      cases ha : iterate (fun q => exec src toks call seeds a q) (toks.length + 1) p [] with
      | none => trivial
      | some r =>
        rw [ha] at hi'
        simp only [needsMarker, heq, Option.map_some]
        cases r with
        | ok t q =>
          unfold plusRes
          split
          · trivial
          · exact hi'
        | _ => exact hi'
  | gather sep a =>
    have he' : safe sep = true ∧ safe a = true := Bool.and_eq_true_iff.mp he
    have h := exec_safe hx hm hc hs a he'.2 p hp
    rw [exec]
    cases ha : exec src toks call seeds a p with
    | none => trivial
    | some r =>
      rw [ha] at h
      cases r with
      | error => exact h
      | ok t q =>
        simp only [Option.bind_some, needsMarker]
        refine iter ?_ _ q h.1 _
        intro i hi'
        have hh := exec_safe hx hm hc hs sep he'.1 i hi'
        cases hh' : exec src toks call seeds sep i with
        | none => trivial
        | some v =>
          rw [hh'] at hh
          cases v with
          | error => exact hh
          | ok _ j => exact weaker (exec_safe hx hm hc hs a he'.2 j hh.1) (by intro h; contradiction)
          | _ => trivial
      | _ => trivial
  | _ => contradiction
termination_by structural e

theorem seq_safe
    (hx : kindAt toks hi = some .Newline)
    (hm : ∀ q, lo ≤ q → q ≤ hi → ∀ k, kindAt toks q = some k → marker chain k = false)
    (hc : ∀ p, Inside lo hi p → ∀ r, localRule r = true → Good lo hi (needs chain r) (call p r))
    (hs : Valid chain lo hi seeds)
    (es : List E) (he : allSafe es = true) (cut : Bool) (acc : List (PTree Value))
    (p : Nat) (hp : Inside lo hi p) :
    Good lo hi (anyNeed chain es) (execSeq src toks call seeds es cut acc p) := by
  cases es with
  | nil => exact ⟨hp, rfl⟩
  | cons e rest =>
    simp only [allSafe, Bool.and_eq_true] at he
    have h := exec_safe hx hm hc hs e he.1 p hp
    rw [execSeq]
    cases hq : exec src toks call seeds e p with
    | none => trivial
    | some r =>
      rw [hq] at h
      cases r with
      | error => exact h
      | ok t q =>
        simp only [anyNeed, h.2, Bool.false_or, Option.bind_some]
        exact seq_safe hx hm hc hs rest he.2 _ _ _ h.1
      | _ => cases cut <;> trivial
termination_by structural es

theorem choice_safe
    (hx : kindAt toks hi = some .Newline)
    (hm : ∀ q, lo ≤ q → q ≤ hi → ∀ k, kindAt toks q = some k → marker chain k = false)
    (hc : ∀ p, Inside lo hi p → ∀ r, localRule r = true → Good lo hi (needs chain r) (call p r))
    (hs : Valid chain lo hi seeds)
    (es : List E) (he : allSafe es = true) (i p : Nat) (hp : Inside lo hi p) :
    Good lo hi (allNeed chain es) (execChoice src toks call seeds es i p) := by
  cases es with
  | nil => trivial
  | cons e rest =>
    simp only [allSafe, Bool.and_eq_true] at he
    have h := exec_safe hx hm hc hs e he.1 p hp
    rw [execChoice]
    cases hq : exec src toks call seeds e p with
    | none => trivial
    | some r =>
      rw [hq] at h
      cases r with
      | error => exact h
      | ok t q => exact ⟨h.1, by simp [allNeed, h.2]⟩
      | fail =>
        exact weaker (choice_safe hx hm hc hs rest he.2 (i+1) p hp) (fun h => (Bool.and_eq_true_iff.mp h).2)
      | cutFail => trivial
termination_by structural es

end
end


theorem grows {lo hi : Nat} {b : Bool} (f : R → Option R)
    (hf : ∀ r, Good lo hi b (some r) → Good lo hi b (f r))
    (n : Nat) (r : R) (hr : Good lo hi b (some r)) (q : Nat) :
    Good lo hi b (growLoop f n r q) := by
  induction n generalizing r q with
  | zero => trivial
  | succ n ih =>
    rw [growLoop]
    have h := hf r hr
    cases hx : f r with
    | none => trivial
    | some v =>
      rw [hx] at h
      cases v with
      | error => exact h
      | ok t p =>
        simp only [Option.bind_some]
        split
        · exact ih _ h _
        · exact hr
      | _ => exact hr

theorem run_safe (chain : Bool) (src : List Nat) (toks : List Tok) (lo hi : Nat)
    (hx : kindAt toks hi = some .Newline)
    (hm : ∀ q, lo ≤ q → q ≤ hi → ∀ k, kindAt toks q = some k → marker chain k = false)
    (n : Nat) (seeds : S) (hs : Valid chain lo hi seeds)
    (p : Nat) (hp : Inside lo hi p) (r : Rule) (hr : localRule r = true) :
    Good lo hi (needs chain r) (run pythonGrammar src toks n seeds p r) := by
  induction n generalizing seeds p r with
  | zero => trivial
  | succ n ih =>
    have kept : Valid chain lo hi (pythonGrammar.keep r seeds) := by
      unfold Grammar.keep
      split
      · intro x he
        contradiction
      · intro x he
        exact hs x (List.mem_filter.mp he).1
    have round (s : S) (h : Valid chain lo hi s) :
        Good lo hi (needs chain r) ((exec src toks (run pythonGrammar src toks n s) s
          (pythonGrammar.body r) p).map (ruleRes pythonGrammar src toks r p)) := by
      have hh := weaker (exec_safe lo hi src toks _ s hx hm (ih s h) h _ (checked r hr) p hp)
        (requires_marker chain r)
      cases he : exec src toks (run pythonGrammar src toks n s) s (pythonGrammar.body r) p with
      | none => trivial
      | some v =>
        rw [he] at hh
        cases v <;> exact hh
    rw [run_succ]
    split
    · refine grows _ ?_ _ _ (by trivial) _
      intro v hv
      apply round
      intro x he
      rcases List.mem_cons.mp he with rfl | he
      · exact hv
      · exact kept x he
    · exact round _ kept

theorem assignment_fails (src : List Nat) (toks : List Tok) (p : Nat)
    (hp : p ≤ toks.length) (h : Clear false toks p) (n : Nat) (hn : fuelBound toks.length ≤ n) :
    parseRule pythonGrammar src toks n .assignment p = some .noMatch := by
  obtain ⟨hi, hx, hle, hm⟩ := h
  have hh := run_safe false src toks p hi hx hm n [] (by intro s hs; contradiction)
    p ⟨Nat.le_refl _, hle⟩ .assignment rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (grammar_fuel_enough src toks .assignment p n hp hn)
  unfold parseRule
  rw [hv]
  rw [hv] at hh
  cases v with
  | ok t q => exact False.elim (Bool.false_ne_true hh.2.symm)
  | error => contradiction
  | _ => rfl

theorem item_fails (src : List Nat) (toks : List Tok) (p : Nat)
    (hp : p ≤ toks.length) (h : Clear true toks p) (n : Nat) (hn : fuelBound toks.length ≤ n) :
    exec src toks (run pythonGrammar src toks n []) [] (.seq [.ref .star_targets, .tok .Equal]) p =
      some .fail := by
  obtain ⟨hi, hx, hle, hm⟩ := h
  have hh := run_safe true src toks p hi hx hm n [] (by intro s hs; contradiction)
    p ⟨Nat.le_refl _, hle⟩ .star_targets rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (grammar_fuel_enough src toks .star_targets p n hp hn)
  rw [hv] at hh
  simp only [exec, execSeq, seedFor, hv, Option.bind_some]
  cases v with
  | ok t q =>
    have hn' : kindAt toks q ≠ some .Equal :=
      fun h => Bool.false_ne_true (hm q hh.1.1 hh.1.2 .Equal h).symm
    simp [hn', Peg.isCut]
  | error => contradiction
  | _ => rfl

end seedbed_python.parser.AssignmentBoundary
