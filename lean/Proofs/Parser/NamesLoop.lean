import Proofs.Parser.SimpleTotal
import Proofs.Parser.Raise
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def nameStep (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Spec.Seeds Spec.Rule Spec.Value)
    (p : Nat) : Option (Spec.Res Spec.Value) :=
  Spec.afterSep (Spec.exec src toks call seeds (.tok .Comma) p)
    (fun p' => Spec.exec src toks call seeds (.tok .Name) p')

theorem name_step_yes (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Spec.Seeds Spec.Rule Spec.Value)
    (p : Nat) (h1 : Spec.kindAt toks p = some .Comma) (h2 : Spec.kindAt toks (p + 1) = some .Name) :
    nameStep src toks call seeds p = some (.ok (.tok (p + 1)) (p + 1 + 1)) := by
  simp [nameStep, Spec.exec, Spec.afterSep, h1, h2]

theorem name_step_no (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Spec.Seeds Spec.Rule Spec.Value)
    (p : Nat) (h : ¬ (Spec.kindAt toks p = some .Comma ∧ Spec.kindAt toks (p + 1) = some .Name)) :
    nameStep src toks call seeds p = some .fail := by
  by_cases h1 : Spec.kindAt toks p = some .Comma
  · have h2 : Spec.kindAt toks (p + 1) ≠ some .Name := fun h2 => h ⟨h1, h2⟩
    simp [nameStep, Spec.exec, Spec.afterSep, h1, h2]
  · simp [nameStep, Spec.exec, Spec.afterSep, h1]

theorem name_iter_yes (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Spec.Seeds Spec.Rule Spec.Value)
    (p k : Nat) (acc : List (Spec.PTree Spec.Value))
    (h1 : Spec.kindAt toks p = some .Comma) (h2 : Spec.kindAt toks (p + 1) = some .Name) :
    Spec.iterate (nameStep src toks call seeds) (k + 1) p acc =
      Spec.iterate (nameStep src toks call seeds) k (p + 1 + 1) (acc ++ [.tok (p + 1)]) := by
  simp [Spec.iterate, name_step_yes src toks call seeds p h1 h2]

theorem name_iter_no (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Spec.Seeds Spec.Rule Spec.Value)
    (p k : Nat) (acc : List (Spec.PTree Spec.Value))
    (h : ¬ (Spec.kindAt toks p = some .Comma ∧ Spec.kindAt toks (p + 1) = some .Name)) :
    Spec.iterate (nameStep src toks call seeds) (k + 1) p acc = some (.ok (.list acc) p) := by
  simp [Spec.iterate, name_step_no src toks call seeds p h]

theorem repeat_name_loop_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (hg : Good toks s)
    (q : statement.NameSequence) (hq : NameSeqOk toks q) :
    statement.repeat_name_loop s q ⦃ r => ∃ ts : List (Spec.PTree Spec.Value),
      r.1.val.length = q.items.val.length + ts.length ∧ q.«end».val ≤ r.2.val ∧ r.2.val ≤ toks.val.length ∧
      (r.2.val = q.«end».val ∨ Spec.kindAt (specToks toks) (r.2.val - 1) = some .Name) ∧
      ∀ (src : List Nat) (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value))
        (seeds : Spec.Seeds Spec.Rule Spec.Value) (k : Nat) (acc : List (Spec.PTree Spec.Value)),
        toks.val.length + 1 ≤ k + q.«end».val →
        Spec.iterate (nameStep src (specToks toks) call seeds) k q.«end».val acc =
          some (.ok (.list (acc ++ ts)) r.2.val) ⦄ := by
  have ht := hg.1
  have hl : s.tokens.val.length = toks.val.length := by rw [ht]
  have hq1 : q.«end».val ≤ toks.val.length := hq.1
  have hq2 : q.items.val.length ≤ q.«end».val + 1 := hq.2
  unfold statement.repeat_name_loop
  step with at_kind_spec s q.«end» .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as
    ⟨b, hb⟩
  split
  · rename_i hb1
    obtain ⟨hlt, hkk⟩ := hb.mp hb1
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as
      ⟨b1, hb2⟩
    split
    · rename_i hb3
      obtain ⟨hlt2, hkk2⟩ := hb2.mp hb3
      step as ⟨i1, hi1⟩
      step as ⟨range⟩
      step as ⟨v, hv⟩
      have hq1 : NameSeqOk toks ⟨v, i1⟩ := by
        have hlt3 : i.val < toks.val.length := by rw [← hl]; exact hlt2
        unfold NameSeqOk
        simp only [hv, List.length_append, List.length_singleton]
        refine ⟨by scalar_tac, by scalar_tac⟩
      step with repeat_name_loop_spec toks s hg ⟨v, i1⟩ hq1 as ⟨r, ts, e1, e2, e3, e4, e5⟩
      have k1 : Spec.kindAt (specToks toks) q.«end».val = some .Comma := kindAt_of_at toks s _ _ ht hlt hkk
      have k2 : Spec.kindAt (specToks toks) (q.«end».val + 1) = some .Name := by
        rw [show q.«end».val + 1 = i.val by scalar_tac]
        exact kindAt_of_at toks s _ _ ht hlt2 hkk2
      refine ⟨.tok i.val :: ts, ?_, ?_, e3, ?_, ?_⟩
      · simp only [hv] at e1
        simp only [List.length_cons]
        scalar_tac
      · scalar_tac
      · right
        rcases e4 with e4 | e4
        · rw [e4, show i1.val - 1 = i.val by scalar_tac]
          exact kindAt_of_at toks s _ _ ht hlt2 hkk2
        · exact e4
      · intro src call seeds k acc hk
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by scalar_tac⟩
        have hi' : i.val = q.«end».val + 1 := by scalar_tac
        rw [name_iter_yes src _ call seeds _ k' acc k1 k2,
          show q.«end».val + 1 + 1 = i1.val by scalar_tac]
        have := e5 src call seeds k' (acc ++ [.tok (q.«end».val + 1)]) (by scalar_tac)
        rw [this, hi']
        simp
    · rename_i hb3
      have k1 : Spec.kindAt (specToks toks) q.«end».val = some .Comma := kindAt_of_at toks s _ _ ht hlt hkk
      have k2 : Spec.kindAt (specToks toks) (q.«end».val + 1) ≠ some .Name := by
        rw [show q.«end».val + 1 = i.val by scalar_tac]
        exact kindAt_of_not_at toks s _ _ ht (fun h => hb3 (hb2.mpr h))
      simp only [WP.spec_ok]
      refine ⟨[], by simp, Nat.le_refl _, by scalar_tac, Or.inl trivial, ?_⟩
      intro src call seeds k acc hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by scalar_tac⟩
      rw [name_iter_no src _ call seeds _ k' acc (fun h => k2 h.2)]
      simp
  · rename_i hb1
    have k1 : Spec.kindAt (specToks toks) q.«end».val ≠ some .Comma :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb1 (hb.mpr h))
    simp only [WP.spec_ok]
    refine ⟨[], by simp, Nat.le_refl _, hq1, Or.inl trivial, ?_⟩
    intro src call seeds k acc hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by scalar_tac⟩
    rw [name_iter_no src _ call seeds _ k' acc (fun h => k1 h.1)]
    simp
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

theorem gathered_names_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) :
    statement.gathered_names s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      (∀ e, r = .Err e → e = .TooLarge ∧ (viewOf s').Big) ∧
      (r = .Ok none → s' = s ∧ Spec.kindAt (specToks toks) pos.val ≠ some .Name) ∧
      ∀ g, r = .Ok (some g) → ∃ (ts : List (Spec.PTree Spec.Value)) (items : List text.TextRange),
        pos.val + 1 ≤ g.«end».val ∧ g.«end».val ≤ toks.val.length ∧
        Spec.kindAt (specToks toks) pos.val = some .Name ∧
        Spec.kindAt (specToks toks) (g.«end».val - 1) = some .Name ∧
        viewOf s' = ⟨(viewOf s).nodes, (viewOf s).lists, (viewOf s).ops, (viewOf s).olists,
          (viewOf s).ids ++ items⟩ ∧
        g.list.start.val = (viewOf s).ids.length ∧ g.list.len.val = items.length ∧
        items.length = ts.length + 1 ∧
        ∀ (src : List Nat) (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value))
          (seeds : Spec.Seeds Spec.Rule Spec.Value),
          Spec.exec src (specToks toks) call seeds (.gather (.tok .Comma) (.tok .Name)) pos.val =
            some (.ok (.list (.tok pos.val :: ts)) g.«end».val) ⦄ := by
  have ht := hg.1
  have hl : s.tokens.val.length = toks.val.length := by rw [ht]
  unfold statement.gathered_names
  step with at_kind_spec s pos .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as
    ⟨b, hb⟩
  split
  · rename_i hb1
    obtain ⟨hlt, hkk⟩ := hb.mp hb1
    have k0 : Spec.kindAt (specToks toks) pos.val = some .Name := kindAt_of_at toks s _ _ ht hlt hkk
    step as ⟨i, hi⟩
    step as ⟨first⟩
    step as ⟨v, hv⟩
    unfold statement.repeat_name
    have hlt3 : pos.val < toks.val.length := by rw [← hl]; exact hlt
    have hq0 : NameSeqOk toks ⟨v, i⟩ := by
      unfold NameSeqOk
      refine ⟨by scalar_tac, by simp only [hv]; scalar_tac⟩
    step with repeat_name_loop_spec toks s hg ⟨v, i⟩ hq0 as ⟨x, ts, f1, f2, f3, f4, f5⟩
    obtain ⟨v1, e1⟩ := x
    simp only [] at f1 f2 f3 f4 f5 ⊢
    step with add_identifiers_content toks s (alloc.vec.Vec.deref v1) hg hr as ⟨r2, s2, g1, g2, g4, g5⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        obtain ⟨he', hbig⟩ := g4 e rfl
        subst he'
        subst_vars
        refine ⟨g1, g2, ?_, ?_, ?_⟩
        · intro e' he'
          injection he' with h
          exact ⟨h.symm, hbig⟩
        · intro h
          cases h
        · intro g h
          cases h
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      simp only [WP.spec_ok]
      obtain ⟨e2, st2, ln2⟩ := g5 val rfl
      refine ⟨g1, g2, rfl, ?_, ?_, ?_⟩
      · intro e' he'
        cases he'
      · intro h
        cases h
      · intro g h
        injection h with h
        injection h with h
        subst h
        refine ⟨ts, (alloc.vec.Vec.deref v1).val, ?_, ?_, k0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only []
          scalar_tac
        · simpa using f3
        · rcases f4 with f4 | f4
          · rw [f4, show i.val - 1 = pos.val by scalar_tac]
            exact k0
          · exact f4
        · exact e2
        · simpa using st2
        · simpa using ln2
        · have h2 := vec_deref_length v1
          simp only [Slice.length] at h2
          rw [h2]
          simp only [hv] at f1
          scalar_tac
        · intro src call seeds
          have := f5 src call seeds (toks.val.length + 1) [.tok pos.val] (by scalar_tac)
          unfold nameStep at this
          simp only [Spec.exec, List.singleton_append, k0, ↓reduceIte, Option.bind_some] at this ⊢
          rw [show pos.val + 1 = i.val by scalar_tac]
          have hlen : (specToks toks).length = toks.val.length := by simp [specToks]
          rw [hlen]
          exact this
  · rename_i hb1
    step*
    refine ⟨hg, Grow.refl _, ?_, ?_, ?_⟩
    · intro e he
      cases he
    · intro _
      exact kindAt_of_not_at toks s _ _ ht (fun h => hb1 (hb.mpr h))
    · intro g h
      cases h

end seedbed_python.parser
