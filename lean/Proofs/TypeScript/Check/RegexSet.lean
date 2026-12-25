import Proofs.TypeScript.Check.RegexSetParts
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.set

open Spec.TypeScript
open view log context hex property ranges set_character

abbrev Goal := Log × Operand → Prop

def Run (ctx : Context) (stack : Stack) (Q : Goal) (m : Result (Action × Log)) : Prop :=
  (do
    let (a, l) ← m
    class_set_loop a ctx l stack) ⦃ Q ⦄

theorem run_ok {ctx : Context} {stack : Stack} {Q : Goal} {a : Action} {l : Log}
    (h : class_set_loop a ctx l stack ⦃ Q ⦄) : Run ctx stack Q (ok (a, l)) := by
  unfold Run
  rw [Std.bind_ok]
  exact h

theorem run_bind {α : Type} {ctx : Context} {stack : Stack} {Q : Goal} {m : Result α}
    {f : α → Result (Action × Log)} {P : α → Prop} (h : m ⦃ P ⦄)
    (g : ∀ x, P x → Run ctx stack Q (f x)) : Run ctx stack Q (Std.bind m f) := by
  unfold Run
  rw [Std.bind_assoc]
  exact WP.spec_bind h g

structure Stands (v : View) (stack : Stack) (fs : List Frame) : Prop where
  live : stack.live.val = fs.length
  slots : stack.slots.val.take fs.length = fs.reverse
  held : fs.length ≤ stack.slots.val.length
  small : stack.slots.val.length ≤ v.spec.size

theorem push_spec {v : View} (fits : v.Fits) {stack : Stack} {fs : List Frame}
    (h : Stands v stack fs) (room : fs.length < v.spec.size) (f : Frame) :
    push stack f ⦃ r => Stands v r (f :: fs) ⦄ := by
  have size := v.spec_size
  have limit := fits.size
  have live := h.live
  have held := h.held
  have small := h.small
  unfold push
  dsimp only
  by_cases reuse : stack.live.val < stack.slots.val.length
  · rw [ite_eq_left (by scalar_tac)]
    have write : (do
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Frame)
          stack.slots stack.live
        ok (back f)) ⦃ r => r = stack.slots.set stack.live f ⦄ := by
      rw [alloc.vec.Vec.index_mut_slice_index]
      step as ⟨old, back, h1, h2⟩
      rw [h2]
    apply WP.spec_bind write
    rintro _ rfl
    step as ⟨i, hi⟩
    have size_ : (stack.slots.val.set stack.live.val f).length = stack.slots.val.length :=
      List.length_set
    have content : (stack.slots.val.set stack.live.val f).take (fs.length + 1) =
        fs.reverse ++ [f] := by
      rw [live, List.take_succ_eq_append_getElem (by rw [List.length_set]; scalar_tac),
        List.take_set_of_le (Nat.le_refl _), h.slots, List.getElem_set_self]
    refine ⟨hi.trans (congrArg (· + 1) live), ?_, ?_, ?_⟩
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, List.length_cons, List.reverse_cons, content]
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, size_, List.length_cons]
      scalar_tac
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, size_]
      exact small
  · rw [ite_eq_right (by scalar_tac)]
    step as ⟨slots, h1⟩
    step as ⟨i, hi⟩
    have full : fs.length = stack.slots.val.length := by scalar_tac
    have all := h.slots
    rw [full, List.take_length] at all
    have long : slots.val.length = fs.length + 1 := by
      rw [h1, List.length_append, full]
      rfl
    refine ⟨hi.trans (congrArg (· + 1) live), ?_, ?_, ?_⟩
    · dsimp only
      rw [List.length_cons, ← long, List.take_length, h1, all, List.reverse_cons]
    · dsimp only
      rw [long, List.length_cons]
    · dsimp only
      rw [long]
      exact room

theorem pop_spec {v : View} {stack : Stack} {f : Frame} {fs : List Frame}
    (h : Stands v stack (f :: fs)) :
    pop stack ⦃ r rest => r = some f ∧ Stands v rest fs ⦄ := by
  have live := h.live
  have held := h.held
  rw [List.length_cons] at live held
  unfold pop
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  have slots := h.slots
  rw [List.length_cons, List.reverse_cons,
    List.take_succ_eq_append_getElem (Nat.lt_of_succ_le held)] at slots
  obtain ⟨front, last⟩ := List.append_inj' slots rfl
  refine ⟨?_, by dsimp only; scalar_tac, front, Nat.le_of_succ_le held, h.small⟩
  rw [hx]
  have same : i.val = fs.length := by scalar_tac
  simp only [same]
  exact congrArg some (List.singleton_inj.mp last)

theorem pop_none {v : View} {stack : Stack} (h : Stands v stack []) :
    pop stack = ok (none, stack) := by
  unfold pop
  exact ite_eq_left (UScalar.eq_of_val_eq h.live)

def Ret (ctx : Context) (s : Seen) (fs : List Frame) (Q : Goal)
    (p : Regex.Read Regex.Operand) : Prop :=
  ∀ stack log o, Stands ctx.input stack fs → Returns ctx.input s p o log →
    class_set_loop (.Give o) ctx log stack ⦃ Q ⦄

abbrev operandAt (ctx : Context) (pos : Nat) : Regex.Read Regex.Operand :=
  Regex.setOperand ctx.spec (Regex.classSet ctx.spec) pos

def Asked (ctx : Context) (pos : Usize) : Prop :=
  ∀ (s : Seen) (log : Log) (fs : List Frame) (stack : Stack) (Q : Goal), Tracks log s →
    Stands ctx.input stack fs → fs.length ≤ pos.val → Ret ctx s fs Q (operandAt ctx pos.val) →
      Run ctx stack Q (ask ctx pos log)

theorem give_run {ctx : Context} {stack : Stack} {f : Frame} {fs : List Frame} {Q : Goal}
    {o : Operand} {log : Log} (h : Stands ctx.input stack (f :: fs))
    (g : ∀ rest, Stands ctx.input rest fs → Run ctx rest Q (resume ctx f o log)) :
    class_set_loop (.Give o) ctx log stack ⦃ Q ⦄ := by
  rw [class_set_loop.eq_def]
  dsimp only
  step with pop_spec h as ⟨r, rest, h1, h2⟩
  subst h1
  exact g rest h2

theorem ask_run {ctx : Context} (fits : ctx.input.Fits) {stack : Stack} {f : Frame}
    {fs : List Frame} {Q : Goal} {pos : Usize} {log : Log} {s' : Seen}
    (low : low_end ctx f log ⦃ after => Tracks after s' ⦄) (h : Stands ctx.input stack fs)
    (deep : fs.length < pos.val) (inside : pos.val < ctx.input.spec.size) (asked : Asked ctx pos)
    (g : Ret ctx s' (f :: fs) Q (operandAt ctx pos.val)) :
    class_set_loop (.Ask f pos) ctx log stack ⦃ Q ⦄ := by
  rw [class_set_loop.eq_def]
  dsimp only
  apply WP.spec_bind low
  intro log1 t1
  apply WP.spec_bind (push_spec fits h (Nat.lt_trans deep inside) f)
  intro stack1 h1
  exact asked s' log1 (f :: fs) stack1 Q t1 h1 deep g

def Ends (ctx : Context) (c : Class) (s : Seen) (fs : List Frame) (Q : Goal)
    (r : Regex.Read Bool) : Prop :=
  ∀ (stack : Stack) (log : Log) (b : Bool) (pos : Usize), Stands ctx.input stack fs →
    b = r.value → Done ctx.input s r.next r.issues pos log → Run ctx stack Q (close ctx c b pos log)

theorem Ends.shift {ctx : Context} {c : Class} {s : Seen} {fs : List Frame} {Q : Goal}
    {value : Bool} {next : Nat} {xs ys : List Regex.Issue}
    (h : Ends ctx c s fs Q ⟨value, next, xs ++ ys⟩) :
    Ends ctx c (s.note ctx.input.spec xs) fs Q ⟨value, next, ys⟩ := by
  intro stack log b pos h1 h2 h3
  exact h stack log b pos h1 h2 ⟨h3.next, by rw [Seen.note_append]; exact h3.log⟩

structure Held (ctx : Context) (c : Class) (fs : List Frame) : Prop where
  deep : fs.length < c.start.val
  asked : ∀ pos : Usize, c.start.val ≤ pos.val → pos.val < ctx.input.spec.size → Asked ctx pos

def Links (ctx : Context) (c : Class) (op : U32) (s : Seen) (fs : List Frame) (Q : Goal)
    (first : Bool) (r : Regex.Read Bool) : Prop :=
  ∀ (stack : Stack) (log : Log) (f : Found), Stands ctx.input stack fs →
    f.value = (if op = 45#u32 then first else r.value) →
      Done ctx.input s r.next r.issues f.next log → Run ctx stack Q (finish_chain ctx c op f log)

theorem low_none {ctx : Context} {f : Frame} {log : Log} {s : Seen} (t : Tracks log s)
    (plain_ : low_end ctx f log = ok log) : low_end ctx f log ⦃ after => Tracks after s ⦄ := by
  rw [plain_]
  exact (WP.spec_ok _).mpr t

theorem chain_run {ctx : Context} (fits : ctx.input.Fits) (c : Class) {fs : List Frame}
    (held : Held ctx c fs) (op : U32) {Q : Goal} (first : Bool) (fuel : Nat) :
    ∀ (s : Seen) (log : Log) (stack : Stack) (f : Found) (strings : Bool),
      ctx.input.spec.size - f.next.val ≤ fuel → c.start.val ≤ f.next.val → Tracks log s →
      Stands ctx.input stack fs → f.value = (if op = 45#u32 then first else strings) →
      Links ctx c op s fs Q first
        (Regex.chain ctx.spec (Regex.classSet ctx.spec) op.val f.next.val strings) →
      Run ctx stack Q (chain ctx c op f log) := by
  induction fuel with
  | zero =>
    intro s log stack f strings left low t h same links
    unfold chain
    apply run_bind (class_end_spec ctx.input f.next)
    rintro b rfl
    have over : Regex.classEnd ctx.input.spec f.next.val = true := by
      rw [Regex.classEnd, decide_eq_true (show f.next.val ≥ ctx.input.spec.size by scalar_tac)]
      rfl
    rw [over, ite_eq_left rfl]
    rw [Regex.chain.eq_def, dite_eq_right (show ¬ f.next.val < ctx.spec.input.size by
      change ¬ f.next.val < ctx.input.spec.size
      scalar_tac)]
      at links
    exact links stack log f h same ⟨rfl, t⟩
  | succ fuel ih =>
    intro s log stack f strings left low t h same links
    unfold chain
    apply run_bind (class_end_spec ctx.input f.next)
    rintro b rfl
    by_cases inside : f.next.val < ctx.input.spec.size
    case neg =>
      have over : Regex.classEnd ctx.input.spec f.next.val = true := by
        rw [Regex.classEnd, decide_eq_true (Nat.le_of_not_lt inside)]
        rfl
      rw [over, ite_eq_left rfl]
      rw [Regex.chain.eq_def, dite_eq_right (show ¬ f.next.val < ctx.spec.input.size from inside)]
        at links
      exact links stack log f h same ⟨rfl, t⟩
    rw [Regex.chain.eq_def, dite_eq_left (show f.next.val < ctx.spec.input.size from inside)] at links
    have close_ : Regex.classEnd ctx.input.spec f.next.val = (ctx.input.spec.code f.next.val == 93) := by
      rw [Regex.classEnd, decide_eq_false (Nat.not_le_of_lt inside), Bool.false_or]
    rw [close_]
    cases last : ctx.input.spec.code f.next.val == 93 with
    | true =>
      rw [ite_eq_left (show (ctx.spec.input.code f.next.val == 93) = true from last)] at links
      rw [ite_eq_left rfl]
      exact links stack log f h same ⟨rfl, t⟩
    | false =>
    rw [ite_eq_right (show ¬ (ctx.spec.input.code f.next.val == 93) = true by
      change ¬ (ctx.input.spec.code f.next.val == 93) = true
      rw [last]
      decide)] at links
    rw [ite_eq_right Bool.false_ne_true]
    dsimp only at links
    apply run_bind (separator_spec fits op f.next inside t)
    rintro ⟨next, log1⟩ h1
    apply run_bind (class_end_spec ctx.input next)
    rintro b rfl
    rw [show ctx.spec.input = ctx.input.spec from rfl, ← h1.next] at links
    cases over : Regex.classEnd ctx.input.spec next.val with
    | true =>
      rw [over, ite_eq_left rfl] at links
      rw [ite_eq_left rfl]
      apply run_bind (note_spec h1.log ctx.input Fault.SetOperand next next)
      intro log2 t2
      rw [← Seen.note_append] at t2
      exact links stack log2 _ h same ⟨rfl, t2⟩
    | false =>
      rw [over, ite_eq_right Bool.false_ne_true] at links
      rw [ite_eq_right Bool.false_ne_true]
      apply run_ok
      have far : c.start.val ≤ next.val := by
        rw [h1.next]
        exact Nat.le_trans low (Regex.separator_ge ..)
      have within := end_inside over
      apply ask_run fits (low_none h1.log rfl) h (Nat.lt_of_lt_of_le held.deep far) within
        (held.asked next far within)
      intro stack2 log2 o h2 got
      apply give_run h2
      intro rest h3
      unfold resume
      dsimp only
      have value_ : (if f.value = true then if op = 45#u32 then ok (o, true) else ok (o, o.strings)
          else ok (o, false) : Result (Operand × Bool)) ⦃ r => r.1 = o ∧
            r.2 = (if op = 45#u32 then first else
              (strings && (operandAt ctx next.val).value.strings)) ⦄ := by
        rw [same, ← got.strings]
        by_cases sub : op = 45#u32
        · simp only [sub, ↓reduceIte]
          cases first <;> exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
        · simp only [sub, ↓reduceIte]
          cases strings <;> exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
      apply run_bind value_
      rintro ⟨o1, b1⟩ ⟨e1, e2⟩
      dsimp only at e1 e2 ⊢
      subst e1
      apply run_bind (after_spec fits f.next o1.next inside)
      intro i hi
      rw [got.done.next] at hi
      have next_ := hi
      apply ih _ log2 rest ⟨b1, i⟩ (strings && (operandAt ctx next.val).value.strings)
        (by dsimp only; scalar_tac) (by dsimp only; scalar_tac) got.done.log h3 e2
      dsimp only
      rw [next_]
      intro stack4 log4 f4 h4 v4 d4
      apply links stack4 log4 f4 h4 v4
      refine ⟨d4.next, ?_⟩
      dsimp only
      rw [Seen.note_append, Seen.note_append]
      exact d4.log

end seedbed_typescript.check.regex.set
