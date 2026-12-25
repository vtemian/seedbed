import Proofs.TypeScript.Check.RegexSet
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.set

open Spec.TypeScript
open view log context hex property ranges set_character

def Settles (ctx : Context) (c : Class) (stack : Stack) (Q : Goal) (m : Result (Union × Log)) :
    Prop :=
  Run ctx stack Q (do
    let (u, l) ← m
    union_loop u ctx c l)

theorem settle_bind {α : Type} {ctx : Context} {c : Class} {stack : Stack} {Q : Goal}
    {m : Result α} {f : α → Result (Union × Log)} {P : α → Prop} (h : m ⦃ P ⦄)
    (g : ∀ x, P x → Settles ctx c stack Q (f x)) : Settles ctx c stack Q (Std.bind m f) := by
  unfold Settles
  rw [Std.bind_assoc]
  exact run_bind h g

theorem settle_next {ctx : Context} {c : Class} {stack : Stack} {Q : Goal} {u : Union} {l : Log}
    (h : Run ctx stack Q (union_loop u ctx c l)) : Settles ctx c stack Q (ok (u, l)) := by
  unfold Settles
  rw [Std.bind_ok]
  exact h

theorem settle_done {ctx : Context} {c : Class} {stack : Stack} {Q : Goal} {a : Action} {l : Log}
    (h : class_set_loop a ctx l stack ⦃ Q ⦄) : Settles ctx c stack Q (ok (.Done a, l)) := by
  apply settle_next
  rw [union_loop.eq_def]
  exact run_ok h

theorem settle_close {ctx : Context} {c : Class} {stack : Stack} {Q : Goal}
    {m : Result (Action × Log)} (h : Run ctx stack Q m) :
    Settles ctx c stack Q (do
      let (a, l) ← m
      ok (.Done a, l)) := by
  unfold Settles Run at *
  rw [Std.bind_assoc, Std.bind_assoc]
  refine Eq.mp (congrArg (fun k => WP.spec (Std.bind m k) Q) (funext ?_)) h
  rintro ⟨a, l⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]
  rw [union_loop.eq_def]
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

def itemAt (ctx : Regex.Context) (pos : Nat) : Regex.Read Regex.Operand :=
  if Regex.setOperator ctx.input pos then
    ⟨⟨some Regex.beyond, false⟩, pos + 2, [⟨.mixedOperators, pos, pos + 2⟩]⟩
  else Regex.setOperand ctx (Regex.classSet ctx) pos

def restAt (ctx : Regex.Context) (invert : Bool) (pos : Nat) (possible : Bool) : Regex.Read Bool :=
  if Regex.classEnd ctx.input pos then ⟨possible, pos, []⟩
  else
    let item := itemAt ctx pos
    let tail := Regex.unionTail ctx (Regex.classSet ctx) invert pos item possible
    ⟨tail.value, tail.next, item.issues ++ tail.issues⟩

theorem tail_generates (ctx : Regex.Context) (invert : Bool) {start : Nat}
    (left : Regex.Read Regex.Operand) (strings : Bool) (inside : start < ctx.input.size) :
    Regex.unionTail ctx (Regex.classSet ctx) invert start left strings =
      let r := Regex.unionStep ctx (Regex.classSet ctx) invert start left
      let tail := restAt ctx invert (max (start + 1) r.next) (strings || r.value)
      ⟨tail.value, tail.next, r.issues ++ tail.issues⟩ := by
  rw [Regex.unionTail.eq_def, dite_eq_left inside]
  unfold restAt itemAt
  dsimp only
  cases Regex.classEnd ctx.input
      (max (start + 1) (Regex.unionStep ctx (Regex.classSet ctx) invert start left).next) with
  | true => simp only [↓reduceIte, List.append_nil]
  | false => simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]

def Unites (ctx : Context) (c : Class) (fs : List Frame) (Q : Goal) (fuel : Nat) : Prop :=
  ∀ (s : Seen) (log : Log) (stack : Stack) (item : Item) (left : Regex.Read Regex.Operand),
    ctx.input.spec.size - item.start.val ≤ fuel → c.start.val ≤ item.start.val →
    c.start.val ≤ left.next → Tracks log s → Stands ctx.input stack fs →
    item.left.character.map (·.val) = left.value.character → item.left.next.val = left.next →
    Ends ctx c s fs Q (Regex.unionTail ctx.spec (Regex.classSet ctx.spec) c.invert item.start.val
      left item.strings) →
    Run ctx stack Q (union_loop (.Next item) ctx c log)

theorem follow_run {ctx : Context} (fits : ctx.input.Fits) {c : Class} {fs : List Frame}
    (held : Held ctx c fs) {Q : Goal} {fuel : Nat} (ih : Unites ctx c fs Q fuel) {s : Seen}
    {log : Log} {stack : Stack} {start : Usize} (found : Found)
    (left : ctx.input.spec.size - start.val ≤ fuel + 1) (inside : start.val < ctx.input.spec.size)
    (low : c.start.val ≤ start.val) (t : Tracks log s) (h : Stands ctx.input stack fs)
    (ends : Ends ctx c s fs Q
      (restAt ctx.spec c.invert (max (start.val + 1) found.next.val) found.value)) :
    Settles ctx c stack Q (follow ctx c start found log) := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold follow
  apply settle_bind (after_spec fits start found.next inside)
  intro pos hpos
  rw [← hpos] at ends
  unfold restAt at ends
  rw [show ctx.spec.input = ctx.input.spec from rfl] at ends
  apply settle_bind (class_end_spec ctx.input pos)
  rintro b rfl
  cases over : Regex.classEnd ctx.input.spec pos.val with
  | true =>
    rw [over, ite_eq_left rfl] at ends
    rw [ite_eq_left rfl]
    exact settle_close (ends stack log found.value pos h rfl ⟨rfl, t⟩)
  | false =>
  rw [over, ite_eq_right Bool.false_ne_true] at ends
  rw [ite_eq_right Bool.false_ne_true]
  have within := end_inside over
  have far : start.val + 1 ≤ pos.val := by scalar_tac
  unfold itemAt at ends
  rw [show ctx.spec.input = ctx.input.spec from rfl] at ends
  apply settle_bind (set_operator_spec ctx.input pos)
  rintro b rfl
  cases twice : Regex.setOperator ctx.input.spec pos.val with
  | true =>
    have more := operator_inside twice
    rw [twice, ite_eq_left rfl] at ends
    rw [ite_eq_left rfl]
    have next_ : pos + 2#usize ⦃ i => i.val = pos.val + 2 ⦄ := by
      step as ⟨i, hi⟩
      exact hi
    apply settle_bind next_
    intro i hi
    apply settle_bind (note_spec t ctx.input Fault.MixedOperators pos i)
    intro log1 t1
    rw [hi] at t1
    apply settle_next
    exact ih _ log1 stack _ ⟨⟨some Regex.beyond, false⟩, pos.val + 2,
      [⟨.mixedOperators, pos.val, pos.val + 2⟩]⟩ (by dsimp only; scalar_tac)
      (by dsimp only; scalar_tac) (by dsimp only; scalar_tac) t1 h
      (congrArg some beyond_val) hi ends.shift
  | false =>
    rw [twice, ite_eq_right Bool.false_ne_true] at ends
    rw [ite_eq_right Bool.false_ne_true]
    apply settle_done
    apply ask_run fits (low_none t rfl) h (by have := held.deep; scalar_tac) within
      (held.asked pos (by scalar_tac) within)
    intro stack2 log2 o h2 got
    apply give_run h2
    intro rest h3
    unfold resume union
    dsimp only
    have grown := Regex.operand_ge ctx.spec (Regex.set_ge ctx.spec pos.val)
    exact ih _ log2 rest _ (operandAt ctx pos.val) (by dsimp only; scalar_tac)
      (by dsimp only; scalar_tac) (Nat.le_trans (by scalar_tac) grown) got.done.log h3 got.character got.done.next
      ends.shift

theorem unites {ctx : Context} (fits : ctx.input.Fits) {c : Class} {fs : List Frame}
    (held : Held ctx c fs) {Q : Goal} (fuel : Nat) : Unites ctx c fs Q fuel := by
  have room := fits.size
  have size := ctx.input.spec_size
  have outside : ∀ (s : Seen) (log : Log) (stack : Stack) (item : Item)
      (left : Regex.Read Regex.Operand), ¬ item.start.val < ctx.input.spec.size → Tracks log s →
      Stands ctx.input stack fs → Ends ctx c s fs Q (Regex.unionTail ctx.spec
        (Regex.classSet ctx.spec) c.invert item.start.val left item.strings) →
      Run ctx stack Q (union_loop (.Next item) ctx c log) := by
    intro s log stack item left far t h ends
    rw [union_loop.eq_def]
    change Settles ctx c stack Q (union_step ctx c item log)
    unfold union_step
    apply settle_bind (size_spec ctx.input)
    intro n hn
    rw [ite_eq_left (by scalar_tac)]
    rw [Regex.unionTail.eq_def,
      dite_eq_right (show ¬ item.start.val < ctx.spec.input.size from far)] at ends
    exact settle_close (ends stack log item.strings item.start h rfl ⟨rfl, t⟩)
  induction fuel with
  | zero =>
    intro s log stack item left few low next_ t h h1 h2 ends
    exact outside s log stack item left (by scalar_tac) t h ends
  | succ fuel ih =>
    intro s log stack item left few low next_ t h h1 h2 ends
    by_cases inside : item.start.val < ctx.input.spec.size
    case neg => exact outside s log stack item left inside t h ends
    rw [union_loop.eq_def]
    change Settles ctx c stack Q (union_step ctx c item log)
    unfold union_step
    apply settle_bind (size_spec ctx.input)
    intro n hn
    rw [ite_eq_right (by scalar_tac)]
    rw [tail_generates ctx.spec c.invert left item.strings inside] at ends
    dsimp only at ends
    have moved := ends.shift
    clear ends
    rw [step_generates] at moved
    apply settle_bind (ranged_spec fits item.left.next)
    rintro b rfl
    rw [h2]
    cases range_ : rangedAt ctx.input.spec left.next with
    | false =>
      rw [show rangedAt ctx.spec.input left.next = false from range_,
        ite_eq_right Bool.false_ne_true] at moved
      rw [ite_eq_right Bool.false_ne_true]
      apply settle_bind (joined_spec fits item.left.next t)
      rintro ⟨i, log1⟩ g
      rw [h2] at g
      apply follow_run fits held ih ⟨item.strings, i⟩ few inside low g.log h
      dsimp only at moved ⊢
      rw [g.next]
      rw [Bool.or_false] at moved
      exact moved
    | true =>
      rw [show rangedAt ctx.spec.input left.next = true from range_, ite_eq_left rfl,
        range_generates] at moved
      rw [ite_eq_left rfl]
      unfold rangedAt at range_
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at range_
      have within := end_inside range_.2
      have one : item.left.next + 1#usize ⦃ i => i.val = left.next + 1 ⦄ := by
        step as ⟨i, hi⟩
        rw [hi, h2]
      apply settle_bind one
      intro i hi
      apply settle_done
      rw [← hi] at moved within
      have low_ : low_end ctx ⟨c, .Right item.start item.left item.strings⟩ log ⦃ after =>
            Tracks after (s.note ctx.input.spec (lowIssues item.start.val left)) ⦄ := by
        unfold low_end lowIssues
        dsimp only
        rw [← h1, ← h2]
        cases item.left.character with
        | none => exact note_spec t _ _ _ _
        | some k => exact (WP.spec_ok _).mpr t
      apply ask_run fits low_ h (by have := held.deep; scalar_tac) within
        (held.asked i (by scalar_tac) within)
      intro stack2 log2 o h3 got
      apply give_run h3
      intro rest h4
      unfold resume
      dsimp only
      apply run_bind (range_end_spec fits c ⟨item.start, item.left, item.strings⟩ h1 h2
        (by scalar_tac) got)
      intro log3 t3
      have value_ : (if item.strings = true then ok (o, true) else ok (o, o.strings) :
          Result (Operand × Bool)) ⦃ r => r.1 = o ∧
            r.2 = (item.strings || (operandAt ctx i.val).value.strings) ⦄ := by
        rw [← got.strings]
        cases item.strings <;> exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
      apply run_bind value_
      rintro ⟨o1, b1⟩ ⟨e1, e2⟩
      dsimp only at e1 e2 ⊢
      subst e1 e2
      unfold union
      apply follow_run fits held ih ⟨_, o1.next⟩ few inside low t3 h4
      dsimp only
      rw [got.done.next, ← Seen.note_append]
      dsimp only at moved
      rw [← hi]
      simp only [List.append_assoc] at moved ⊢
      exact moved

end seedbed_typescript.check.regex.set
