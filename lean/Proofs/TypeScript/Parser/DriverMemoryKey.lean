import Proofs.TypeScript.Parser.FullArena
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

theorem full.projectClass_inj {a b : Initial.ClassMemberFlags}
    (h : full.projectClass a = full.projectClass b) : a = b := by
  cases a
  cases b
  simp only [full.projectClass, full.ClassMemberFlags.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem full.project_inj {a b : Initial.Context} (mode : a.mode = b.mode)
    (entry : (full.project b).jsx_entry = .Expression)
    (same : full.project a = full.project b) : a = b := by
  obtain ⟨ma, fa⟩ := a
  obtain ⟨mb, fb⟩ := b
  have ea : (full.project ⟨ma, fa⟩).jsx_entry = .Expression := by rw [same, entry]
  cases fa with | mk _ _ _ _ _ _ _ _ _ ca ja
  cases fb with | mk _ _ _ _ _ _ _ _ _ cb jb
  cases ja <;> simp only [full.project, full.projectEntry, reduceCtorEq] at ea
  cases jb <;> simp only [full.project, full.projectEntry, reduceCtorEq] at entry
  simp only [full.project, full.Context.mk.injEq] at same
  have hc : ca = cb := by
    cases ca <;> cases cb <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq, and_false,
        ] at same
    · rfl
    · exact congrArg some (full.projectClass_inj (by simp_all))
  simp_all

namespace driver.memory

def Plain (c : full.Context) : Prop := c.jsx_entry = .Expression ∧ c.declaration_export = none

theorem plain_spec (c : full.Context) : plain c ⦃ b => b = true → Plain c ⦄ := by
  unfold plain Plain
  cases c.jsx_entry <;> cases c.declaration_export <;> simp [core.option.Option.is_none]

theorem same_member_spec (a b : Option full.ClassMemberFlags) :
    same_member a b ⦃ r => r = true → a = b ⦄ := by
  unfold same_member
  rcases a with _ | ⟨_, _, _⟩ <;> rcases b with _ | ⟨_, _, _⟩ <;> simp
  repeat' split
  all_goals simp_all

theorem same_scope_spec (a b : full.Context) :
    same_scope a b ⦃ r => r = true → a.ambient = b.ambient ∧ a.allow_in = b.allow_in ∧
      a.yield_context = b.yield_context ∧ a.await_context = b.await_context ∧
      a.parameter_outer_await = b.parameter_outer_await ∧
      a.allow_arrow_return = b.allow_arrow_return ∧ a.decorator = b.decorator ∧
      a.allow_conditional_type = b.allow_conditional_type ⦄ := by
  unfold same_scope
  repeat' split
  all_goals simp_all

theorem same_context_spec {a b : full.Context} (ha : Plain a) (hb : Plain b) :
    same_context a b ⦃ r => r = true → a = b ⦄ := by
  unfold same_context
  apply WP.spec_bind (same_scope_spec a b)
  intro r scope
  cases r with
  | false => simp
  | true =>
    have scope := scope rfl
    simp only [↓reduceIte]
    repeat' split
    all_goals try simp
    apply WP.spec_mono (same_member_spec a.class_member b.class_member)
    intro r member eq
    have member := member eq
    obtain ⟨ea, da⟩ := ha
    obtain ⟨eb, db⟩ := hb
    cases a
    cases b
    simp_all

private theorem modes_spec {a b : full.Context} (x y : token.Mode) (ha : Plain a) (hb : Plain b) :
    (do
      let b1 ← is_tsx x
      let b2 ← is_tsx y
      if b1 = b2 then same_context a b else ok false) ⦃ r => r = true → x = y ∧ a = b ⦄ := by
  cases x <;> cases y <;> simp only [is_tsx, Std.bind_ok]
  · rw [ite_eq_left trivial]
    exact WP.spec_mono (same_context_spec ha hb) fun _ same eq => ⟨trivial, same eq⟩
  · simp
  · simp
  · rw [ite_eq_left trivial]
    exact WP.spec_mono (same_context_spec ha hb) fun _ same eq => ⟨trivial, same eq⟩

theorem same_spec {a b : Missed} (ha : Plain a.context) (hb : Plain b.context) :
    same a b ⦃ r => r = true → a = b ⦄ := by
  obtain ⟨ga, ma, pa, ca⟩ := a
  obtain ⟨gb, mb, pb, cb⟩ := b
  unfold same
  dsimp only
  split
  · rename_i pos
    subst pos
    have rest := modes_spec ma mb ha hb
    cases ga <;> cases gb <;> simp only [code, Std.bind_ok]
    case Arrow.Arrow | Method.Method | Mapped.Mapped | Arguments.Arguments =>
      rw [ite_eq_left trivial]
      apply WP.spec_mono rest
      intro r same eq
      obtain ⟨rfl, rfl⟩ := same eq
      rfl
    all_goals simp
  · simp

theorem flags_spec (c : full.Context) : flags c ⦃ n => n.val ≤ 60 ⦄ := by
  unfold flags
  have extend (on : Bool) (n k : Usize) (small : n.val + k.val ≤ 60) :
      (if on = true then n + k else ok n) ⦃ r => r.val ≤ n.val + k.val ⦄ := by
    cases on with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      step as ⟨r, hr⟩
      scalar_tac
  apply WP.spec_bind (extend c.await_context 0#usize 4#usize (by decide))
  intro a ha
  apply WP.spec_bind (extend c.parameter_outer_await a 8#usize (by scalar_tac))
  intro b hb
  apply WP.spec_bind (extend c.type_probe b 16#usize (by scalar_tac))
  intro d hd
  apply WP.spec_mono (extend c.allow_arrow_return d 32#usize (by scalar_tac))
  intro r hr
  scalar_tac

theorem index_spec (m : Missed) : index m ⦃ _ => True ⦄ := by
  unfold index
  simp only [SPREAD, WAYS, STRIDE]
  have code_bound : code m.guess ⦃ n => n.val ≤ 3 ⦄ := by
    unfold code
    cases m.guess <;> simp
  step as ⟨i, hi⟩
  have small : i.val < 8192 := by
    rw [hi]
    exact Nat.mod_lt _ (by decide)
  step as ⟨i1, h1⟩
  step with flags_spec m.context as ⟨i2, h2⟩
  step with code_bound as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩

end driver.memory
end seedbed_typescript.parser
