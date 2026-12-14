import Proofs.Parser.Chain
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

inductive DelOk : Spec.Node → Prop
  | attribute (v : Spec.Node) (a sp : Spec.Span) : DelOk (.attribute v a .Del sp)
  | subscript (v s : Spec.Node) (sp : Spec.Span) : DelOk (.subscript v s .Del sp)
  | name (sp : Spec.Span) : DelOk (.name .Del sp)
  | tuple (es : List Spec.Node) (sp : Spec.Span) (h : ∀ e ∈ es, DelOk e) : DelOk (.tuple es .Del sp)
  | list (es : List Spec.Node) (sp : Spec.Span) (h : ∀ e ∈ es, DelOk e) : DelOk (.list es .Del sp)

def DelV : Spec.Value → Prop
  | .node a => DelOk a
  | .nodes ns => ∀ a ∈ ns, DelOk a
  | _ => True

section generic

variable {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Spec.Tok)
  (call : Nat → R → Option (Spec.Res V)) (seeds : Spec.Seeds R V)

theorem execSeq_cons_ok (e : Spec.Peg R) (rest : List (Spec.Peg R)) (cut : Bool)
    (acc : List (Spec.PTree V)) (p : Nat) (T : Spec.PTree V) (q : Nat)
    (h : Spec.execSeq src toks call seeds (e :: rest) cut acc p = some (.ok T q)) :
    ∃ t q', Spec.exec src toks call seeds e p = some (.ok t q') ∧
      Spec.execSeq src toks call seeds rest (cut || e.isCut) (acc ++ [t]) q' = some (.ok T q) := by
  simp only [Spec.execSeq] at h
  cases hx : Spec.exec src toks call seeds e p with
  | none => simp [hx] at h
  | some r =>
    cases r with
    | ok t q' => exact ⟨t, q', rfl, by simpa [hx] using h⟩
    | fail => simp [hx] at h; split at h <;> simp at h
    | cutFail => simp [hx] at h; split at h <;> simp at h
    | error => simp [hx] at h

theorem execSeq_nil_ok (cut : Bool) (acc : List (Spec.PTree V)) (p : Nat) (T : Spec.PTree V) (q : Nat)
    (h : Spec.execSeq src toks call seeds ([] : List (Spec.Peg R)) cut acc p = some (.ok T q)) :
    T = .seq acc ∧ q = p := by
  simp only [Spec.execSeq, Option.some.injEq, Spec.Res.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem execChoice_ok (alts : List (Spec.Peg R)) (i p : Nat) (T : Spec.PTree V) (q : Nat)
    (h : Spec.execChoice src toks call seeds alts i p = some (.ok T q)) :
    ∃ j a t, alts[j]? = some a ∧ T = .alt (i + j) t ∧ Spec.exec src toks call seeds a p = some (.ok t q) := by
  induction alts generalizing i with
  | nil => simp [Spec.execChoice] at h
  | cons a rest ih =>
    simp only [Spec.execChoice] at h
    cases hx : Spec.exec src toks call seeds a p with
    | none => simp [hx] at h
    | some r =>
      cases r with
      | ok t q' =>
        simp only [hx, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, a, t, rfl, by simp, hx⟩
      | fail =>
        simp only [hx, Option.bind_some] at h
        obtain ⟨j, b, t, hj, hT, hb⟩ := ih (i + 1) h
        exact ⟨j + 1, b, t, hj, by rw [hT, Nat.add_assoc, Nat.add_comm 1 j], hb⟩
      | cutFail => simp [hx] at h
      | error => simp [hx] at h

theorem iterate_all (P : Spec.PTree V → Prop) (step : Nat → Option (Spec.Res V))
    (hs : ∀ p t q, step p = some (.ok t q) → P t) :
    ∀ (k p : Nat) (acc : List (Spec.PTree V)) (T : Spec.PTree V) (q : Nat),
      (∀ x ∈ acc, P x) → Spec.iterate step k p acc = some (.ok T q) →
        ∃ L, T = .list L ∧ ∀ x ∈ L, P x := by
  intro k
  induction k with
  | zero => intro p acc T q _ h; simp [Spec.iterate] at h
  | succ k ih =>
    intro p acc T q hacc h
    simp only [Spec.iterate] at h
    cases hx : step p with
    | none => simp [hx] at h
    | some r =>
      cases r with
      | ok t q' =>
        simp only [hx, Option.bind_some] at h
        split at h
        · exact ih q' _ T q (by
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hacc y hy
            · rw [List.mem_singleton.mp hy]; exact hs p t q' hx) h
        · simp only [Option.some.injEq, Spec.Res.ok.injEq] at h
          exact ⟨acc, h.1.symm, hacc⟩
      | fail =>
        simp only [hx, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq] at h
        exact ⟨acc, h.1.symm, hacc⟩
      | cutFail =>
        simp only [hx, Option.bind_some, Option.some.injEq, Spec.Res.ok.injEq] at h
        exact ⟨acc, h.1.symm, hacc⟩
      | error => simp [hx] at h

theorem gather_inv (P : Spec.PTree V → Prop) (sep e : Spec.Peg R) (p : Nat) (T : Spec.PTree V) (q : Nat)
    (he : ∀ p' t q', Spec.exec src toks call seeds e p' = some (.ok t q') → P t)
    (h : Spec.exec src toks call seeds (.gather sep e) p = some (.ok T q)) :
    ∃ L, T = .list L ∧ ∀ x ∈ L, P x := by
  simp only [Spec.exec] at h
  cases hx : Spec.exec src toks call seeds e p with
  | none => simp [hx] at h
  | some r =>
    cases r with
    | ok t q' =>
      simp only [hx, Option.bind_some] at h
      refine iterate_all P _ ?_ _ _ _ _ _ (by
        intro y hy
        rw [List.mem_singleton.mp hy]; exact he p t q' hx) h
      intro p' t q'' hs
      simp only [Spec.afterSep] at hs
      cases hy : Spec.exec src toks call seeds sep p' with
      | none => simp [hy] at hs
      | some r2 =>
        cases r2 with
        | ok _ q3 =>
          simp only [hy, Option.bind_some] at hs
          exact he q3 t q'' hs
        | fail => simp [hy] at hs
        | cutFail => simp [hy] at hs
        | error => simp [hy] at hs
    | fail => simp [hx] at h
    | cutFail => simp [hx] at h
    | error => simp [hx] at h

theorem exec_opt_ok (e : Spec.Peg R) (p : Nat) (T : Spec.PTree V) (q : Nat)
    (h : Spec.exec src toks call seeds (.opt e) p = some (.ok T q)) :
    (∃ t q', Spec.exec src toks call seeds e p = some (.ok t q') ∧ T = .opt (some t)) ∨ T = .opt none := by
  simp only [Spec.exec] at h
  cases hx : Spec.exec src toks call seeds e p with
  | none => simp [hx] at h
  | some r =>
    cases r with
    | ok t q' =>
      simp only [hx, Option.map_some, Option.some.injEq, Spec.optRes, Spec.Res.ok.injEq] at h
      exact Or.inl ⟨t, q', rfl, h.1.symm⟩
    | fail =>
      simp only [hx, Option.map_some, Option.some.injEq, Spec.optRes, Spec.Res.ok.injEq] at h
      exact Or.inr h.1.symm
    | cutFail =>
      simp only [hx, Option.map_some, Option.some.injEq, Spec.optRes, Spec.Res.ok.injEq] at h
      exact Or.inr h.1.symm
    | error => simp [hx, Spec.optRes] at h

end generic

end seedbed_python.parser
