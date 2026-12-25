import Proofs.TypeScript.Check.RegexSetRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.set

open Spec.TypeScript
open view log context hex property ranges set_character

theorem finish_links {ctx : Context} {c : Class} {op : U32} {s : Seen} {fs : List Frame} {Q : Goal}
    {first : Bool} {r : Regex.Read Bool}
    (ends : Ends ctx c s fs Q ⟨if op = 45#u32 then first else r.value, r.next, r.issues ++
      if op = 45#u32 then [] else if (c.invert && r.value) = true then
        [Regex.Issue.mk .stringComplement c.start.val r.next] else []⟩) : Links ctx c op s fs Q first r := by
  intro stack log f h value_ done
  unfold finish_chain
  by_cases sub : op = 45#u32
  · subst sub
    rw [ite_eq_right (by simp)]
    have plain_ : (ok (ctx, c, f, log) : Result (Context × Class × Found × Log)) ⦃
        q => q = (ctx, c, f, log) ⦄ := (WP.spec_ok _).mpr rfl
    apply run_bind plain_
    rintro _ rfl
    apply ends stack log f.value f.next h value_
    refine ⟨done.next, ?_⟩
    dsimp only
    rw [ite_eq_left rfl, List.append_nil]
    exact done.log
  · rw [ite_eq_left (bne_iff_ne.mpr sub)]
    rw [ite_eq_right sub] at value_
    simp only [sub, ↓reduceIte] at ends
    have noted : (do
        let (k, f1, l) ←
          if c.invert then do
            let (c1, l1) ←
              if f.value then do
                let log2 ← note log ctx.input Fault.StringComplement c.start f.next
                ok (ctx, log2)
              else ok (ctx, log)
            ok (c1, f, l1)
          else ok (ctx, f, log)
        ok (k, c, f1, l)) ⦃ q => q.1 = ctx ∧ q.2.1 = c ∧ q.2.2.1 = f ∧
          Tracks q.2.2.2 (s.note ctx.input.spec (r.issues ++
            if (c.invert && r.value) = true then [⟨.stringComplement, c.start.val, r.next⟩]
              else [])) ⦄ := by
      rw [Seen.note_append, ← value_, ← done.next]
      cases c.invert with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_and,
          ]
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, done.log⟩
      | true =>
        cases f.value with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, Bool.and_false]
          exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, done.log⟩
        | true =>
          simp only [↓reduceIte, Std.bind_assoc, Bool.and_true]
          apply WP.spec_bind (note_spec done.log ctx.input Fault.StringComplement c.start f.next)
          intro log2 t2
          simp only [Std.uncurry_apply_pair, Std.bind_ok]
          exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, t2⟩
    apply run_bind noted
    rintro ⟨k, c1, f1, l⟩ ⟨e1, e2, e3, t⟩
    dsimp only at e1 e2 e3 t ⊢
    subst e1 e2 e3
    exact ends stack l f1.value f1.next h value_ ⟨done.next, t⟩

def bodyValue (ctx : Regex.Context) (start : Nat) (invert : Bool)
    (first : Regex.Read Regex.Operand) : Regex.Read Bool :=
  let c := ctx.input.code first.next
  let nested := Regex.classSet ctx
  if Regex.setOperator ctx.input first.next then
    let tail := Regex.chain ctx nested c first.next first.value.strings
    let sub := c == 45
    let possible := if sub then first.value.strings else tail.value
    let problem := if invert && possible then
        [Regex.Issue.mk .stringComplement start (if sub then first.next else tail.next)]
      else []
    ⟨possible, tail.next, if sub then problem ++ tail.issues else tail.issues ++ problem⟩
  else
    let ordinary := c != 45 && c != 38
    let left := if ordinary then Regex.complementIssue invert start first else []
    let tail := Regex.unionTail ctx nested invert start first (ordinary && first.value.strings)
    ⟨tail.value, tail.next, left ++ tail.issues⟩

theorem body_value (ctx : Regex.Context) (start : Nat) (invert : Bool)
    (first : Regex.Read Regex.Operand) :
    Regex.bodyFrom ctx (Regex.classSet ctx) start invert first =
      let r := bodyValue ctx start invert first
      ⟨!invert && r.value, r.next, first.issues ++ r.issues⟩ := by
  unfold Regex.bodyFrom bodyValue
  dsimp only
  cases Regex.setOperator ctx.input first.next with
  | true => rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]

theorem after_first_run {ctx : Context} (fits : ctx.input.Fits) {c : Class} {fs : List Frame}
    (held : Held ctx c fs) {Q : Goal} {s : Seen} {log : Log} {stack : Stack} {o : Operand}
    {first : Regex.Read Regex.Operand} (low : c.start.val ≤ first.next)
    (h1 : o.character.map (·.val) = first.value.character) (h2 : o.strings = first.value.strings)
    (h3 : o.next.val = first.next) (t : Tracks log s) (h : Stands ctx.input stack fs)
    (ends : Ends ctx c s fs Q (bodyValue ctx.spec c.start.val c.invert first)) :
    Run ctx stack Q (after_first ctx c o log) := by
  unfold after_first
  apply run_bind (code_spec ctx.input o.next)
  intro op hop
  apply run_bind (set_operator_spec ctx.input o.next)
  rintro b rfl
  rw [h3] at hop ⊢
  unfold bodyValue at ends
  dsimp only at ends
  rw [show ctx.spec.input = ctx.input.spec from rfl, ← hop,
    show (op.val == 45) = decide (op = 45#u32) from beq_of op 45#u32] at ends
  cases sign : Regex.setOperator ctx.input.spec first.next with
  | true =>
    rw [sign, ite_eq_left rfl] at ends
    rw [ite_eq_left rfl]
    have noted : (if op = 45#u32 then do
          let log2 ← complement ctx c c.start o log
          ok (c, log2)
        else ok (c, log)) ⦃ q => q.1 = c ∧ Tracks q.2 (s.note ctx.input.spec
          (if op = 45#u32 then if (c.invert && first.value.strings) = true then
            [⟨.stringComplement, c.start.val, first.next⟩] else [] else [])) ⦄ := by
      by_cases sub : op = 45#u32
      · rw [ite_eq_left sub, ite_eq_left sub]
        apply WP.spec_bind (complement_spec ctx c c.start t)
        intro log2 t2
        rw [h2, h3] at t2
        exact (WP.spec_ok _).mpr ⟨rfl, t2⟩
      · rw [ite_eq_right sub, ite_eq_right sub]
        exact (WP.spec_ok _).mpr ⟨rfl, t⟩
    apply run_bind noted
    rintro ⟨c1, log1⟩ ⟨e1, t1⟩
    dsimp only at e1 t1 ⊢
    subst e1
    apply chain_run fits c1 held op first.value.strings _ _ log1 stack ⟨o.strings, o.next⟩
      first.value.strings (Nat.le_refl _) (by dsimp only; scalar_tac) t1 h
      (by dsimp only; rw [h2]; split <;> rfl)
    dsimp only
    rw [h3]
    apply finish_links
    by_cases sub : op = 45#u32
    · simp only [sub, decide_true, ↓reduceIte] at ends ⊢
      rw [List.append_nil]
      exact ends.shift
    · simp only [sub, decide_false, Bool.false_eq_true, ↓reduceIte] at ends ⊢
      exact ends
  | false =>
    rw [sign, ite_eq_right Bool.false_ne_true] at ends
    rw [ite_eq_right Bool.false_ne_true]
    apply run_bind (sign_known op)
    rintro b rfl
    have flip : (op.val != 45 && op.val != 38) = !(op.val == 45 || op.val == 38) := by
      cases h1 : op.val == 45 <;> cases h2 : op.val == 38 <;> simp_all
    rw [flip] at ends
    generalize (op.val == 45 || op.val == 38) = sign_ at ends ⊢
    have noted : (if ¬ sign_ = true then do
          let log2 ← complement ctx c c.start o log
          ok (c, log2)
        else ok (c, log)) ⦃ q => q.1 = c ∧ Tracks q.2 (s.note ctx.input.spec
          (if (!sign_) = true then Regex.complementIssue c.invert c.start.val first else [])) ⦄ := by
      cases sign_ with
      | false =>
        simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Bool.not_false]
        apply WP.spec_bind (complement_spec ctx c c.start t)
        intro log2 t2
        rw [h2, h3] at t2
        exact (WP.spec_ok _).mpr ⟨rfl, t2⟩
      | true => exact (WP.spec_ok _).mpr ⟨rfl, t⟩
    apply run_bind noted
    rintro ⟨c1, log1⟩ ⟨e1, t1⟩
    dsimp only at e1 t1 ⊢
    subst e1
    have value_ : (if ¬ sign_ = true then ok o.strings else ok false : Result Bool) ⦃ q =>
        q = (!sign_ && first.value.strings) ⦄ := by
      rw [← h2]
      cases sign_ <;> exact (WP.spec_ok _).mpr rfl
    apply run_bind value_
    rintro b rfl
    unfold union
    exact unites fits held _ _ log1 stack ⟨c1.start, o, _⟩ first (Nat.le_refl _) (Nat.le_refl _)
      low t1 h h1 h3 ends.shift

theorem close_ends {ctx : Context} {c : Class} {s : Seen} {fs : List Frame} {Q : Goal}
    {r : Regex.Read Bool} (ret : Ret ctx s fs Q ⟨⟨none, !c.invert && r.value⟩,
      (ctx.input.spec.expectCode 93 r.next).next,
        r.issues ++ (ctx.input.spec.expectCode 93 r.next).issues⟩) (fits : ctx.input.Fits) :
    Ends ctx c s fs Q r := by
  intro stack log b pos h value_ done
  unfold close
  apply run_bind (expect_spec fits 93#u32 (by decide) pos done.log)
  rintro ⟨next, log1⟩ g
  rw [← done.next] at ret
  obtain ⟨g1, g2⟩ := g
  simp only [Std.uncurry_apply_pair]
  cases invert : c.invert with
  | true =>
    rw [invert] at ret
    rw [ite_eq_left rfl]
    exact run_ok (ret stack log1 _ h ⟨rfl, rfl, g1, by rw [Seen.note_append]; exact g2⟩)
  | false =>
    rw [invert] at ret
    rw [ite_eq_right Bool.false_ne_true]
    exact run_ok (ret stack log1 _ h ⟨rfl, value_, g1, by
      rw [Seen.note_append]
      exact g2⟩)

theorem open_run {ctx : Context} (fits : ctx.input.Fits) {pos : Usize}
    (inside : pos.val < ctx.input.spec.size) (asked : ∀ next : Usize, pos.val < next.val →
      next.val < ctx.input.spec.size → Asked ctx next) {s : Seen} {log : Log} {fs : List Frame}
    {stack : Stack} {Q : Goal} (t : Tracks log s) (h : Stands ctx.input stack fs)
    (deep : fs.length ≤ pos.val) (ret : Ret ctx s fs Q (Regex.classValue
      (Regex.classSet ctx.spec pos.val))) :
    Run ctx stack Q («open» ctx pos log) := by
  have room := fits.size
  have size := ctx.input.spec_size
  rw [Regex.set_unfold ctx.spec inside] at ret
  unfold «open»
  apply run_bind (ahead_spec ctx.input pos 1#usize)
  intro mark hmark
  rw [show ctx.spec.input = ctx.input.spec from rfl,
    show ctx.input.spec.code (pos.val + 1) = mark.val from hmark.symm,
    show (mark.val == 94) = decide (mark = 94#u32) from beq_of mark 94#u32] at ret
  have begin_ : (if mark = 94#u32 then pos + 2#usize else pos + 1#usize) ⦃ i => i.val =
      if decide (mark = 94#u32) = true then pos.val + 2 else pos.val + 1 ⦄ := by
    by_cases caret : mark = 94#u32
    · subst caret
      have more := code_at hmark (by decide)
      rw [ite_eq_left rfl, ite_eq_left (decide_eq_true rfl)]
      step as ⟨i, hi⟩
      exact hi
    · rw [ite_eq_right caret,
        ite_eq_right (show ¬ decide (mark = 94#u32) = true by simpa using caret)]
      step as ⟨i, hi⟩
      exact hi
  apply run_bind begin_
  intro start hs
  rw [← hs] at ret
  have far : pos.val < start.val := by
    rw [hs]
    split <;> scalar_tac
  have held : Held ctx ⟨decide (mark = 94#u32), start⟩ fs :=
    ⟨Nat.lt_of_le_of_lt deep far, fun next a b => asked next (Nat.lt_of_lt_of_le far a) b⟩
  rw [Regex.body_generates, show ctx.spec.input = ctx.input.spec from rfl] at ret
  apply run_bind (class_end_spec ctx.input start)
  rintro b rfl
  cases over : Regex.classEnd ctx.input.spec start.val with
  | true =>
    rw [over, ite_eq_left rfl] at ret
    rw [ite_eq_left rfl]
    have ends : Ends ctx ⟨decide (mark = 94#u32), start⟩ s fs Q ⟨false, start.val, []⟩ :=
      close_ends (by simpa [Regex.classValue] using ret) fits
    exact ends stack log false start h rfl ⟨rfl, t⟩
  | false =>
  rw [over, ite_eq_right Bool.false_ne_true, body_value] at ret
  rw [ite_eq_right Bool.false_ne_true]
  dsimp only at ret
  have ends : Ends ctx ⟨decide (mark = 94#u32), start⟩ s fs Q
      ⟨(bodyValue ctx.spec start.val (decide (mark = 94#u32))
          (Regex.firstOperand ctx.spec (Regex.classSet ctx.spec) start.val)).value,
        (bodyValue ctx.spec start.val (decide (mark = 94#u32))
          (Regex.firstOperand ctx.spec (Regex.classSet ctx.spec) start.val)).next,
        (Regex.firstOperand ctx.spec (Regex.classSet ctx.spec) start.val).issues ++
          (bodyValue ctx.spec start.val (decide (mark = 94#u32))
            (Regex.firstOperand ctx.spec (Regex.classSet ctx.spec) start.val)).issues⟩ :=
    close_ends ret fits
  have grown := Regex.first_ge ctx.spec (Regex.set_ge ctx.spec start.val)
  apply run_bind (set_operator_spec ctx.input start)
  rintro b rfl
  unfold Regex.firstOperand at ends grown
  rw [show ctx.spec.input = ctx.input.spec from rfl] at ends grown
  cases sign : Regex.setOperator ctx.input.spec start.val with
  | true =>
    rw [sign, ite_eq_left rfl] at ends grown
    rw [ite_eq_left rfl]
    apply run_bind (note_spec t ctx.input Fault.SetOperand start start)
    intro log1 t1
    exact after_first_run fits held (first := ⟨⟨none, false⟩, start.val,
      [⟨.setOperand, start.val, start.val⟩]⟩) (Nat.le_refl _) rfl rfl rfl t1 h ends.shift
  | false =>
    rw [sign, ite_eq_right Bool.false_ne_true] at ends grown
    rw [ite_eq_right Bool.false_ne_true]
    apply run_ok
    have within := end_inside over
    apply ask_run fits (low_none t rfl) h held.deep within (asked start far within)
    intro stack2 log2 o h2 got
    apply give_run h2
    intro rest h3
    unfold resume
    dsimp only
    exact after_first_run fits held grown got.character got.strings got.done.next got.done.log h3
      ends.shift

theorem operand_class (ctx : Regex.Context) (nested : Nat → Regex.Read Bool) {pos : Nat}
    (h : ctx.input.code pos = 91) :
    Regex.setOperand ctx nested pos = Regex.classValue (nested pos) := by
  unfold Regex.setOperand
  dsimp only
  rw [h]
  rfl

theorem asked_all {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) : Asked ctx pos := by
  induction n : ctx.input.spec.size - pos.val using Nat.strong_induction_on generalizing pos with
  | _ n ih =>
    intro s log fs stack Q t h deep ret
    unfold ask
    apply run_bind (code_spec ctx.input pos)
    intro c hc
    by_cases nested : c = 91#u32
    · subst nested
      rw [ite_eq_left rfl]
      rw [operandAt, operand_class ctx.spec _ hc.symm] at ret
      exact open_run fits inside (fun next a b => ih _ (by scalar_tac) next b rfl) t h deep ret
    · rw [ite_eq_right nested]
      have plain_ : ctx.input.spec.code pos.val ≠ 91 := by
        rw [← hc]
        exact fun e => nested (UScalar.eq_of_val_eq e)
      apply run_bind (leaf_spec fits (Regex.classSet ctx.spec) pos inside plain_ t)
      rintro ⟨o, log1⟩ got
      exact run_ok (ret stack log1 o h got)

@[step]
theorem class_set_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    class_set ctx pos log ⦃ next after =>
      Done ctx.input s (Regex.classSet ctx.spec pos.val).next
        (Regex.classSet ctx.spec pos.val).issues next after ⦄ := by
  have empty_ : Stands ctx.input ⟨alloc.vec.Vec.new Frame, 0#usize⟩ [] :=
    ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩
  have ran := open_run fits inside (fun next _ b => asked_all fits next b) t empty_ (Nat.zero_le _)
    (Q := fun r => Done ctx.input s (Regex.classSet ctx.spec pos.val).next
      (Regex.classSet ctx.spec pos.val).issues r.2.next r.1) (by
        intro stack log1 o h got
        rw [class_set_loop.eq_def]
        dsimp only
        rw [pop_none h, Std.bind_ok]
        exact (WP.spec_ok _).mpr got.done)
  have same : class_set ctx pos log = Std.bind (do
      let (action, log1) ← «open» ctx pos log
      class_set_loop action ctx log1 ⟨alloc.vec.Vec.new Frame, 0#usize⟩)
        (Std.uncurry fun log2 found => ok (found.next, log2)) := by
    unfold class_set
    rw [Std.bind_assoc]
    refine congrArg (Std.bind («open» ctx pos log)) (funext ?_)
    rintro ⟨a, l⟩
    simp only [Std.uncurry_apply_pair]
  rw [same]
  apply WP.spec_bind ran
  rintro ⟨log2, found⟩ got
  simp only [Std.uncurry_apply_pair]
  exact (WP.spec_ok _).mpr got

end seedbed_typescript.check.regex.set
