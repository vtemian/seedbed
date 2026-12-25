import Proofs.TypeScript.Check.RegexSetCharacter
import Spec.TypeScript.Regex.Set
open Aeneas Aeneas.Std Result

namespace Spec.TypeScript.Regex

theorem View.skip_ge (v : View) (accept : Nat → Bool) (pos : Nat) : pos ≤ v.skip accept pos := by
  by_cases h : pos ≤ v.size
  · exact (v.skip_bounds accept h).1
  · rw [View.skip.eq_def, dite_eq_right (fun g => h (Nat.le_of_lt g))]

theorem expect_ge (v : View) (c pos : Nat) : pos ≤ (v.expectCode c pos).next := by
  unfold View.expectCode
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

theorem word_ge (v : View) (pos : Nat) : pos ≤ (word v pos).next :=
  v.skip_ge _ pos

theorem pair_ge (v : View) (start : Nat) (key : Read String) :
    key.next + 1 ≤ (propertyPair v start key).next :=
  word_ge v _

theorem single_ge (mode : Mode) (negated : Bool) (start : Nat) (key : Read String) :
    (singleProperty mode negated start key).next = key.next := by
  unfold singleProperty
  dsimp only
  split_ifs <;> rfl

theorem class_ge {ctx : Context} {pos : Nat} {p : Read Bool} (h : classEscape ctx pos = some p) :
    pos ≤ p.next := by
  rw [seedbed_typescript.check.regex.property.class_generates] at h
  dsimp only at h
  split_ifs at h
  · rw [← Option.some.inj h]
    exact Nat.le_add_right _ _
  · rw [← Option.some.inj h]
    unfold seedbed_typescript.check.regex.property.bracedAt
    dsimp only
    refine Nat.le_trans ?_ (expect_ge ..)
    have := word_ge ctx.input (pos + 3)
    split
    · have := pair_ge ctx.input (pos + 3) (word ctx.input (pos + 3))
      scalar_tac
    · rw [single_ge]
      scalar_tac
  · rw [← Option.some.inj h]
    exact Nat.le_add_right _ _

theorem hex_ge (ctx : Context) (pos : Nat) : pos ≤ (hexEscape ctx pos).next := by
  have fixed (count : Nat) : pos ≤ (fixedHex ctx pos count).next := by
    have a := (ctx.input.hexRun_bounds (pos + 2) 0 count).1
    have b := (ctx.input.hexRun_bounds ((ctx.input.hexRun (pos + 2) 0 count).next + 2) 0 4).1
    unfold fixedHex
    dsimp only
    split_ifs <;> dsimp only <;> scalar_tac
  unfold hexEscape
  split_ifs
  · exact fixed 2
  · have a := (ctx.input.hexRun_bounds (pos + 3) 0 (ctx.input.size - (pos + 3))).1
    unfold bracedHex
    dsimp only
    split_ifs <;> scalar_tac
  · exact fixed 4

theorem character_ge (ctx : Context) (pos : Nat) (atom : Bool) :
    pos ≤ (characterEscape ctx pos atom).next := by
  rw [seedbed_typescript.check.regex.escape.character_generates]
  dsimp only
  split_ifs
  · unfold control
    dsimp only
    split_ifs <;> dsimp only <;> scalar_tac
  · exact hex_ge ctx pos
  · unfold octal
    dsimp only
    split
    · exact Nat.le_add_right _ _
    · dsimp only
      rw [Nat.add_assoc]
      exact Nat.le_add_right _ _
  · unfold seedbed_typescript.check.regex.escape.plainAt
    split
    · exact Nat.le_add_right _ _
    · split
      · exact Nat.le_add_right _ _
      · split <;> exact Nat.le_add_right _ _

theorem source_ge (ctx : Context) (pos : Nat) : pos ≤ (ctx.sourcePoint pos).next := by
  unfold Context.sourcePoint
  split <;> exact Nat.le_add_right _ _

theorem set_character_ge (ctx : Context) (pos : Nat) : pos ≤ (setCharacter ctx pos).next := by
  unfold setCharacter
  dsimp only
  split_ifs
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _
  · exact character_ge ctx pos false
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact source_ge ctx pos

theorem contents_ge (ctx : Context) (pos count : Nat) (strings : Bool) :
    pos ≤ (stringContents ctx pos count strings).next := by
  induction n : ctx.input.size - pos using Nat.strong_induction_on generalizing pos count strings with
  | _ n ih =>
    rw [stringContents.eq_def]
    split
    next inside =>
      dsimp only
      split_ifs
      · exact Nat.le_succ _
      · exact Nat.le_trans (Nat.le_succ _) (ih _ (by scalar_tac) (pos + 1) 0 _ rfl)
      · exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _))
          (ih _ (by scalar_tac) (max (pos + 1) (setCharacter ctx pos).next) (count + 1) strings rfl)
    · exact Nat.le_refl _

theorem disjunction_ge (ctx : Context) (pos : Nat) : pos ≤ (stringDisjunction ctx pos).next := by
  unfold stringDisjunction
  split
  · exact Nat.le_trans (Nat.le_add_right _ _) (contents_ge ..)
  · exact Nat.le_add_right _ _

theorem operand_ge (ctx : Context) {nested : Nat → Read Bool} {pos : Nat}
    (h : pos ≤ (nested pos).next) : pos ≤ (setOperand ctx nested pos).next := by
  unfold setOperand
  dsimp only
  split_ifs
  · exact h
  · cases found : classEscape ctx pos with
    | some r => exact class_ge found
    | none => exact disjunction_ge ctx pos
  · cases found : classEscape ctx pos with
    | some r => exact class_ge found
    | none => exact set_character_ge ctx pos
  · exact set_character_ge ctx pos

theorem separator_ge (v : View) (op pos : Nat) : pos ≤ (separator v op pos).next := by
  unfold separator
  dsimp only
  split_ifs <;> dsimp only <;> scalar_tac

theorem chain_ge (ctx : Context) (nested : Nat → Read Bool) (op pos : Nat) (strings : Bool) :
    pos ≤ (chain ctx nested op pos strings).next := by
  induction n : ctx.input.size - pos using Nat.strong_induction_on generalizing pos strings with
  | _ n ih =>
    rw [chain.eq_def]
    split
    next inside =>
      split
      · exact Nat.le_refl _
      dsimp only
      split
      · exact separator_ge ..
      · exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _))
          (ih _ (by scalar_tac) _ _ rfl)
    · exact Nat.le_refl _

theorem union_ge (ctx : Context) (nested : Nat → Read Bool) (invert : Bool) (start : Nat)
    (left : Read Operand) (strings : Bool) :
    start ≤ (unionTail ctx nested invert start left strings).next := by
  induction n : ctx.input.size - start using Nat.strong_induction_on
    generalizing start left strings with
  | _ n ih =>
    rw [unionTail.eq_def]
    split
    next inside =>
      dsimp only
      split
      · exact Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _)
      · exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _))
          (ih _ (by scalar_tac) _ _ _ rfl)
    · exact Nat.le_refl _

def firstOperand (ctx : Context) (nested : Nat → Read Bool) (start : Nat) : Read Operand :=
  if setOperator ctx.input start then
    Read.mk (Operand.mk none false) start [⟨.setOperand, start, start⟩]
  else setOperand ctx nested start

def bodyFrom (ctx : Context) (nested : Nat → Read Bool) (start : Nat) (invert : Bool)
    (first : Read Operand) : Read Bool :=
  let v := ctx.input
  let pos := first.next
  let c := v.code pos
  if setOperator v pos then
    let tail := chain ctx nested c pos first.value.strings
    let sub := c == 45
    let possible := if sub then first.value.strings else tail.value
    let problem := if invert && possible then
        [Issue.mk .stringComplement start (if sub then pos else tail.next)]
      else []
    let errors := if sub then problem ++ tail.issues else tail.issues ++ problem
    ⟨!invert && possible, tail.next, first.issues ++ errors⟩
  else
    let ordinary := c != 45 && c != 38
    let left := if ordinary then complementIssue invert start first else []
    let tail := unionTail ctx nested invert start first (ordinary && first.value.strings)
    ⟨!invert && tail.value, tail.next, first.issues ++ left ++ tail.issues⟩

theorem body_generates (ctx : Context) (nested : Nat → Read Bool) (start : Nat) (invert : Bool) :
    setBody ctx nested start invert =
      if classEnd ctx.input start then ⟨false, start, []⟩
      else bodyFrom ctx nested start invert (firstOperand ctx nested start) := rfl

theorem first_ge (ctx : Context) {nested : Nat → Read Bool} {start : Nat}
    (h : start ≤ (nested start).next) : start ≤ (firstOperand ctx nested start).next := by
  unfold firstOperand
  split
  · exact Nat.le_refl _
  · exact operand_ge ctx h

theorem body_ge (ctx : Context) {nested : Nat → Read Bool} (h : ∀ p, p ≤ (nested p).next)
    (start : Nat) (invert : Bool) : start ≤ (setBody ctx nested start invert).next := by
  rw [body_generates]
  split
  · exact Nat.le_refl _
  have first := first_ge ctx (h start)
  generalize firstOperand ctx nested start = r at first
  unfold bodyFrom
  dsimp only
  split
  · exact Nat.le_trans first (chain_ge ..)
  · exact union_ge ..

theorem set_ge (ctx : Context) (pos : Nat) : pos ≤ (classSet ctx pos).next := by
  induction n : ctx.input.size - pos using Nat.strong_induction_on generalizing pos with
  | _ n ih =>
    rw [classSet.eq_def]
    split
    next inside =>
      dsimp only
      refine Nat.le_trans (Nat.le_trans ?_ (body_ge ctx ?_ _ _)) (expect_ge ..)
      · split <;> exact Nat.le_add_right _ _
      · intro p
        exact Nat.le_trans (Nat.le_max_right _ _) (ih _ (by scalar_tac) (max (pos + 1) p) rfl)
    · exact Nat.le_refl _

theorem operand_congr (ctx : Context) {f g : Nat → Read Bool} {pos : Nat} (h : f pos = g pos) :
    setOperand ctx f pos = setOperand ctx g pos := by
  unfold setOperand
  rw [h]

theorem chain_congr (ctx : Context) {f g : Nat → Read Bool} {k : Nat} (h : ∀ p, k ≤ p → f p = g p)
    (op pos : Nat) (strings : Bool) (low : k ≤ pos) :
    chain ctx f op pos strings = chain ctx g op pos strings := by
  induction n : ctx.input.size - pos using Nat.strong_induction_on generalizing pos strings with
  | _ n ih =>
    rw [chain.eq_def, chain.eq_def ctx g]
    split
    next inside =>
      dsimp only
      rw [operand_congr ctx (h _ (Nat.le_trans low (separator_ge ctx.input op pos))),
        ih _ (by scalar_tac) (max (pos + 1) _) _ (by scalar_tac) rfl]
    · rfl

theorem range_congr (ctx : Context) {f g : Nat → Read Bool} {k : Nat} (h : ∀ p, k ≤ p → f p = g p)
    (invert : Bool) (start : Nat) (left : Read Operand) (low : k ≤ left.next) :
    unionStep ctx f invert start left = unionStep ctx g invert start left := by
  unfold unionStep setRange
  dsimp only
  rw [operand_congr ctx (h (left.next + 1) (Nat.le_trans low (Nat.le_succ _)))]

theorem union_congr (ctx : Context) {f g : Nat → Read Bool} {k : Nat} (h : ∀ p, k ≤ p → f p = g p)
    (grow : ∀ p, p ≤ (g p).next) (invert : Bool) (start : Nat) (left : Read Operand)
    (strings : Bool) (low : k ≤ start) (next_ : k ≤ left.next) :
    unionTail ctx f invert start left strings = unionTail ctx g invert start left strings := by
  induction n : ctx.input.size - start using Nat.strong_induction_on
    generalizing start left strings with
  | _ n ih =>
    rw [unionTail.eq_def, unionTail.eq_def ctx g, range_congr ctx h invert start left next_]
    split
    next inside =>
      dsimp only
      generalize he : max (start + 1) (unionStep ctx g invert start left).next = pos
      have far : start + 1 ≤ pos := by rw [← he]; exact Nat.le_max_left _ _
      rw [operand_congr ctx (h pos (by scalar_tac))]
      rw [ih _ (by scalar_tac) pos _ _ (by scalar_tac) ?_ rfl]
      split
      · dsimp only
        scalar_tac
      · exact Nat.le_trans (by scalar_tac) (operand_ge ctx (grow pos))
    · rfl

theorem body_congr (ctx : Context) {f g : Nat → Read Bool} {start : Nat}
    (h : ∀ p, start ≤ p → f p = g p) (grow : ∀ p, p ≤ (g p).next) (invert : Bool) :
    setBody ctx f start invert = setBody ctx g start invert := by
  rw [body_generates, body_generates]
  have same : firstOperand ctx f start = firstOperand ctx g start := by
    unfold firstOperand
    rw [operand_congr ctx (h start (Nat.le_refl _))]
  have first := first_ge ctx (grow start)
  rw [same]
  generalize firstOperand ctx g start = r at first
  unfold bodyFrom
  dsimp only
  rw [chain_congr ctx h _ _ _ first, union_congr ctx h grow invert start _ _ (Nat.le_refl _) first]

theorem set_unfold (ctx : Context) {pos : Nat} (inside : pos < ctx.input.size) :
    let start := if ctx.input.code (pos + 1) == 94 then pos + 2 else pos + 1
    let result := setBody ctx (classSet ctx) start (ctx.input.code (pos + 1) == 94)
    classSet ctx pos = ⟨result.value, (ctx.input.expectCode 93 result.next).next,
      result.issues ++ (ctx.input.expectCode 93 result.next).issues⟩ := by
  dsimp only
  rw [classSet.eq_def, dite_eq_left inside]
  dsimp only
  rw [body_congr ctx (g := classSet ctx) ?_ (set_ge ctx)]
  intro p low
  rw [Nat.max_eq_right (Nat.le_trans ?_ low)]
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

theorem chain_free (ctx : Context) (nested : Nat → Read Bool) (op pos : Nat) (a b : Bool) :
    (chain ctx nested op pos a).next = (chain ctx nested op pos b).next ∧
      (chain ctx nested op pos a).issues = (chain ctx nested op pos b).issues := by
  induction n : ctx.input.size - pos using Nat.strong_induction_on generalizing pos a b with
  | _ n ih =>
    rw [chain.eq_def, chain.eq_def ctx nested op pos b]
    split
    next inside =>
      split
      · exact ⟨rfl, rfl⟩
      dsimp only
      split
      · exact ⟨rfl, rfl⟩
      · obtain ⟨h1, h2⟩ := ih _ (by scalar_tac) (max (pos + 1)
          (setOperand ctx nested (separator ctx.input op pos).next).next)
          (a && (setOperand ctx nested (separator ctx.input op pos).next).value.strings)
          (b && (setOperand ctx nested (separator ctx.input op pos).next).value.strings) rfl
        dsimp only
        rw [h1, h2]
        exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

end Spec.TypeScript.Regex
