import Proofs.TypeScript.Check.RegexName
import Spec.TypeScript.Regex.Property
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.property

open Spec.TypeScript
open view log context hex
open seedbed_typescript.check.regex.«name»

theorem skip_step (v : Regex.View) {accept : Nat → Bool} {pos : Nat} (h : pos < v.size)
    (ok_ : accept (v.code pos) = true) : v.skip accept pos = v.skip accept (pos + 1) := by
  rw [Regex.View.skip.eq_def, dite_eq_left h, ite_eq_left ok_]

theorem skip_stop (v : Regex.View) {accept : Nat → Bool} {pos : Nat}
    (off : accept (v.code pos) = false) : v.skip accept pos = pos := by
  rw [Regex.View.skip.eq_def]
  split
  · rw [off]
    rfl
  · rfl

theorem slice_append (v : Regex.View) {i j k : Nat} (h : i ≤ j) (g : j ≤ k) (fits : k ≤ v.size) :
    v.slice i k = v.slice i j ++ v.slice j k := by
  induction n : j - i generalizing i with
  | zero =>
    have : i = j := by scalar_tac
    subst this
    rw [slice_done v (Nat.le_refl _)]
    rfl
  | succ n ih =>
    rw [slice_step v (by scalar_tac : i < k) fits, slice_step v (by scalar_tac : i < j) (by scalar_tac),
      ih (i := i + 1) (by scalar_tac) (by scalar_tac)]
    rfl

theorem slice_snoc (v : Regex.View) {i j : Nat} (h : i ≤ j) (fits : j < v.size) :
    v.slice i (j + 1) = v.slice i j ++ [v.code j] := by
  rw [slice_append v h (Nat.le_succ j) fits, slice_step v (Nat.lt_succ_self j) fits,
    slice_done v (Nat.le_refl _)]

theorem slice_length (v : Regex.View) {i j : Nat} (fits : j ≤ v.size) :
    (v.slice i j).length = j - i := by
  have : v.size = v.units.size := rfl
  simp [Regex.View.slice]
  scalar_tac

def accepted (c : Nat) : Bool := c != 36 && Initial.namePart c

def digitOf (c : Nat) : Nat :=
  if 48 ≤ c ∧ c ≤ 57 then c - 47
  else if 65 ≤ c ∧ c ≤ 90 then c - 54
  else if c = 95 then 37
  else if 97 ≤ c ∧ c ≤ 122 then c - 59
  else 0

theorem accepted_iff (c : Nat) : accepted c = true ↔
    (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 90) ∨ c = 95 ∨ (97 ≤ c ∧ c ≤ 122) := by
  simp only [accepted, Initial.namePart, Initial.nameStart, Initial.digit, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
  scalar_tac

theorem digit_bounds {c : Nat} (h : accepted c = true) : 1 ≤ digitOf c ∧ digitOf c < 64 := by
  rw [accepted_iff] at h
  unfold digitOf
  split_ifs <;> scalar_tac

theorem digit_inj {c d : Nat} (g : accepted d = true)
    (same : digitOf c = digitOf d) : c = d := by
  rw [accepted_iff] at g
  unfold digitOf at same
  split_ifs at same <;> scalar_tac

theorem letter_spec (c : U32) : letter c ⦃ r =>
    r.map (·.val) = if accepted c.val = true then some (digitOf c.val) else none ⦄ := by
  by_cases under : c.val = 95
  · rw [show c = 95#u32 from UScalar.eq_of_val_eq under]
    exact (WP.spec_ok (some 37#u32)).mpr (by decide)
  unfold letter
  by_cases h : accepted c.val = true
  · rw [ite_eq_left h]
    rw [accepted_iff] at h
    unfold digitOf
    split_ifs <;> try split
    all_goals first
      | (exfalso; scalar_tac)
      | exact absurd (by decide) under
      | (step as ⟨r, hr⟩; simp only [Option.map_some, Option.some.injEq]; scalar_tac)
  · rw [ite_eq_right h]
    rw [accepted_iff] at h
    split_ifs <;> try split
    all_goals first
      | (exfalso; scalar_tac)
      | exact (WP.spec_ok _).mpr rfl
      | exact absurd (by decide) under

def pack (l : List Nat) : Nat := l.foldl (fun n c => n * 64 + digitOf c) 0

theorem pack_snoc (l : List Nat) (c : Nat) : pack (l ++ [c]) = pack l * 64 + digitOf c := by
  simp [pack]

theorem pack_lt (l : List Nat) (h : ∀ c ∈ l, accepted c = true) : pack l < 64 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l c ih =>
    have low := ih fun d hd => h d (List.mem_append_left _ hd)
    have digit := (digit_bounds (h c (by simp))).2
    rw [pack_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    scalar_tac

theorem pack_inj (a : List Nat) : ∀ b : List Nat, (∀ c ∈ a, accepted c = true) →
    (∀ c ∈ b, accepted c = true) → pack a = pack b → a = b := by
  induction a using List.reverseRecOn with
  | nil =>
    intro b _ hb same
    cases b using List.reverseRecOn with
    | nil => rfl
    | append_singleton b c =>
      have := (digit_bounds (hb c (by simp))).1
      rw [pack_snoc] at same
      change 0 = _ at same
      scalar_tac
  | append_singleton a c ih =>
    intro b ha hb same
    have low := digit_bounds (ha c (by simp))
    cases b using List.reverseRecOn with
    | nil =>
      rw [pack_snoc] at same
      change _ = 0 at same
      scalar_tac
    | append_singleton b d =>
      have high := digit_bounds (hb d (by simp))
      rw [pack_snoc, pack_snoc] at same
      have one : pack a = pack b := by scalar_tac
      have two : digitOf c = digitOf d := by scalar_tac
      rw [digit_inj (hb d (by simp)) two,
        ih b (fun e he => ha e (List.mem_append_left _ he))
          (fun e he => hb e (List.mem_append_left _ he)) one]

def encode (l : List Nat) : Nat × Nat :=
  (if l.length ≤ 42 then pack (l.take 21) else 0, pack ((l.drop 21).take 21))

theorem encode_inj {a b : List Nat} (ha : ∀ c ∈ a, accepted c = true)
    (hb : ∀ c ∈ b, accepted c = true) (some_ : b ≠ []) (few : b.length ≤ 42)
    (same : encode a = encode b) : a = b := by
  obtain ⟨one, two⟩ := Prod.mk.inj same
  rw [ite_eq_left few] at one
  have full : a.length ≤ 42 := by
    by_contra long
    rw [ite_eq_right long] at one
    have empty := pack_inj [] (b.take 21) (by simp) (fun c hc => hb c (List.mem_of_mem_take hc)) one
    have := congrArg List.length empty
    have pos := List.length_pos_iff.mpr some_
    simp only [List.length_nil, List.length_take] at this
    scalar_tac
  rw [ite_eq_left full] at one
  have front := pack_inj _ _ (fun c hc => ha c (List.mem_of_mem_take hc))
    (fun c hc => hb c (List.mem_of_mem_take hc)) one
  have back := pack_inj _ _ (fun c hc => ha c (List.mem_of_mem_drop (List.mem_of_mem_take hc)))
    (fun c hc => hb c (List.mem_of_mem_drop (List.mem_of_mem_take hc))) two
  rw [List.take_of_length_le (by simp; scalar_tac), List.take_of_length_le (by simp; scalar_tac)]
    at back
  rw [← List.take_append_drop 21 a, front, back, List.take_append_drop]

def pairOf (w : property_data.Word) : Nat × Nat := (w.head.val, w.tail.val)

def codes (s : String) : List Nat := s.toList.map Char.toNat

def text (l : List Nat) : String := String.ofList (l.map Char.ofNat)

theorem codes_text {l : List Nat} (h : ∀ c ∈ l, accepted c = true) : codes (text l) = l := by
  unfold codes text
  rw [String.toList_ofList, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro c hc
  have low := (accepted_iff c).mp (h c hc)
  have valid : c.isValidChar := .inl (by scalar_tac)
  simp [Char.ofNat, valid, Char.toNat, Char.ofNatAux]

theorem text_codes (s : String) : text (codes s) = s := by
  unfold codes text
  rw [List.map_map]
  have : (Char.ofNat ∘ Char.toNat) = id := by
    funext c
    exact Char.ofNat_toNat c
  rw [this, List.map_id, String.ofList_toList]

def proper (s : String) : Bool :=
  (codes s).all accepted && !(codes s).isEmpty && decide ((codes s).length ≤ 42)

theorem encoded_contains {table : List String} (good : table.all proper = true) {l : List Nat}
    (h : ∀ c ∈ l, accepted c = true) :
    (table.map (encode ∘ codes)).contains (encode l) = table.contains (text l) := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨s, member, same⟩
    have p := List.all_eq_true.mp good s member
    simp only [proper, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq] at p
    rw [encode_inj h p.1.1 p.1.2 p.2 same.symm, text_codes]
    exact member
  · intro member
    exact ⟨text l, member, by rw [codes_text h]⟩

theorem listed_loop_spec (table : Slice property_data.Word) (w : property_data.Word) (fuel : Nat) :
    ∀ i : Usize, table.val.length - i.val ≤ fuel → listed_loop table w i ⦃ r =>
      r = ((table.val.drop i.val).map pairOf).contains (pairOf w) ⦄ := by
  induction fuel with
  | zero =>
    intro i left
    rw [listed_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
  | succ fuel ih =>
    intro i left
    rw [listed_loop.eq_def]
    dsimp only
    by_cases more : i.val < table.val.length
    case neg =>
      rw [ite_eq_right (by scalar_tac), List.drop_eq_nil_of_le (by scalar_tac)]
      exact (WP.spec_ok _).mpr rfl
    rw [ite_eq_left (by scalar_tac), List.drop_eq_getElem_cons more]
    step as ⟨x, hx⟩
    rw [List.map_cons, List.contains_cons, ← hx]
    by_cases same : pairOf w = pairOf x
    · obtain ⟨a, b⟩ := Prod.mk.inj same
      rw [ite_eq_left (UScalar.eq_of_val_eq a.symm), ite_eq_left (UScalar.eq_of_val_eq b.symm),
        same]
      simp
    · have off : (pairOf w == pairOf x) = false := beq_eq_false_iff_ne.mpr same
      rw [off, Bool.false_or]
      split_ifs with a b
      · exact absurd (by rw [pairOf, pairOf, a, b]) same
      · step as ⟨n, hn⟩
        rw [← hn]
        exact ih n (by scalar_tac)
      · step as ⟨n, hn⟩
        rw [← hn]
        exact ih n (by scalar_tac)

theorem listed_spec (table : Slice property_data.Word) (w : property_data.Word) :
    listed table w ⦃ r => r = (table.val.map pairOf).contains (pairOf w) ⦄ := by
  unfold listed
  exact listed_loop_spec table w _ 0#usize (Nat.le_refl _)

structure Word_ (l : List Nat) (w : property_data.Word) : Prop where
  known : ∀ c ∈ l, accepted c = true
  pair : pairOf w = encode l

theorem slice_val {α : Type} {N : Usize} (arr : Std.Array α N) : arr.to_slice.val = arr.val := by
  simp [Array.to_slice]

theorem listed_known {N : Usize} {arr : Std.Array property_data.Word N} {table : List String}
    (good : table.all proper = true) (same : arr.val.map pairOf = table.map (encode ∘ codes))
    {l : List Nat} {w : property_data.Word} (h : Word_ l w) :
    listed arr.to_slice w ⦃ r => r = table.contains (text l) ⦄ := by
  apply WP.spec_mono (listed_spec arr.to_slice w)
  rintro r rfl
  rw [slice_val, same, h.pair, encoded_contains good h.known]

theorem strings_table : property_data.STRINGS.val.map pairOf =
    Regex.PropertyData.strings.map (encode ∘ codes) := by
  decide +kernel

theorem strings_proper : Regex.PropertyData.strings.all proper = true := by
  decide +kernel

theorem category_table : property_data.CATEGORY_0.val.map pairOf ++
    property_data.CATEGORY_1.val.map pairOf =
      Regex.PropertyData.categories.map (encode ∘ codes) := by
  decide +kernel

theorem category_proper : Regex.PropertyData.categories.all proper = true := by
  decide +kernel

theorem binary_table : property_data.BINARY_0.val.map pairOf ++
    property_data.BINARY_1.val.map pairOf =
      Regex.PropertyData.binary.map (encode ∘ codes) := by
  decide +kernel

theorem binary_proper : Regex.PropertyData.binary.all proper = true := by
  decide +kernel

theorem script_table : property_data.SCRIPT_0.val.map pairOf ++
    (property_data.SCRIPT_1.val.map pairOf ++ (property_data.SCRIPT_2.val.map pairOf ++
      (property_data.SCRIPT_3.val.map pairOf ++ (property_data.SCRIPT_4.val.map pairOf ++
        property_data.SCRIPT_5.val.map pairOf)))) =
      Regex.PropertyData.scripts.map (encode ∘ codes) := by
  decide +kernel

theorem script_proper : Regex.PropertyData.scripts.all proper = true := by
  decide +kernel

@[step]
theorem category_spec {l : List Nat} {w : property_data.Word} (h : Word_ l w) :
    property_data.category w ⦃ r => r = Regex.PropertyData.categories.contains (text l) ⦄ := by
  rw [← encoded_contains category_proper h.known, ← category_table, ← h.pair, List.contains_append]
  unfold property_data.category
  simp only [lift, Std.bind_ok]
  step with listed_spec as ⟨a, ha⟩
  rw [slice_val] at ha
  rw [← ha]
  cases a with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    apply WP.spec_mono (listed_spec _ _)
    rintro r rfl
    rw [slice_val]
    rfl

@[step]
theorem binary_spec {l : List Nat} {w : property_data.Word} (h : Word_ l w) :
    property_data.binary w ⦃ r => r = Regex.PropertyData.binary.contains (text l) ⦄ := by
  rw [← encoded_contains binary_proper h.known, ← binary_table, ← h.pair, List.contains_append]
  unfold property_data.binary
  simp only [lift, Std.bind_ok]
  step with listed_spec as ⟨a, ha⟩
  rw [slice_val] at ha
  rw [← ha]
  cases a with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    apply WP.spec_mono (listed_spec _ _)
    rintro r rfl
    rw [slice_val]
    rfl

@[step]
theorem script_spec {l : List Nat} {w : property_data.Word} (h : Word_ l w) :
    property_data.script w ⦃ r => r = Regex.PropertyData.scripts.contains (text l) ⦄ := by
  rw [← encoded_contains script_proper h.known, ← script_table, ← h.pair]
  simp only [List.contains_append]
  unfold property_data.script
  simp only [lift, Std.bind_ok]
  step with listed_spec as ⟨a, ha⟩
  rw [slice_val] at ha
  rw [← ha]
  cases a with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  step with listed_spec as ⟨a, ha⟩
  rw [slice_val] at ha
  rw [← ha]
  cases a with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  step with listed_spec as ⟨a, ha⟩
  rw [slice_val] at ha
  rw [← ha]
  cases a with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  step with listed_spec as ⟨a, ha⟩
  rw [slice_val] at ha
  rw [← ha]
  cases a with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
  step with listed_spec as ⟨a, ha⟩
  rw [slice_val] at ha
  rw [← ha]
  cases a with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    apply WP.spec_mono (listed_spec _ _)
    rintro r rfl
    rw [slice_val]
    rfl

end seedbed_typescript.check.regex.property
