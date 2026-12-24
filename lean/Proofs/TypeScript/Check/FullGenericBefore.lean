import Proofs.TypeScript.Check.FullChoiceReservedTypeNameBody
import Proofs.TypeScript.Check.FullGenericModifiers
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.generic_parameter

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

def Totals.view (t : Totals) : Full.Generics.Totals := ⟨t.defaulted, t.duplicate⟩

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {key : Option check_keys.Key} {xs : Option (List Nat)}

private theorem updated_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (valid : check_keys.Valid src key xs) (st : Totals) :
    updated src x h key st ⦃ r => r.view = Full.Generics.add (specSource src) xs st.view n ⦄ := by
  obtain ⟨first, eq, ok⟩ := parser.file.result_of_spec
    (has_spec (key := 84#usize) (role := "default") all incoming rfl)
  subst first
  rw [updated]
  obtain ⟨defaulted, duplicate⟩ := st
  have some_key : prior_key src x h
      ⦃ r => check_keys.Valid src r (Full.Generics.siblingKey (specSource src) n) ⦄ := by
    rw [prior_key]
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
    intro value rel
    unfold Full.Generics.siblingKey
    generalize n.atRole "name" = answer at rel ⊢
    cases rel with
    | none => exact (WP.spec_ok _).mpr .none
    | some hdr => exact reserved_type_name.decoded_spec hdr src
  cases duplicate with
  | true =>
    cases defaulted <;>
      simp only [eq, Std.bind_ok, Full.Generics.add, Totals.view, Bool.true_or, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte] <;>
      exact (WP.spec_ok _).mpr rfl
  | false =>
    obtain ⟨r, hr, good⟩ := parser.file.result_of_spec some_key
    obtain ⟨_, same, rfl⟩ := parser.file.result_of_spec (check_keys.present_equal_spec valid good)
    cases defaulted <;> simp only [eq, hr, same, Std.bind_ok, Full.Generics.add,
      Full.Generics.matchesKey, Totals.view, Bool.false_or, Bool.true_or, Bool.false_eq_true,
      ↓reduceIte] <;>
      exact (WP.spec_ok _).mpr rfl

private def siblings (src : Slice U8) (x : SourceFile) (find : Search) (slot : Usize) :
    ListLoop Totals Totals where
  run i st := before_loop i src x find.parent find.start find.key st slot
  done _ st := ok st
  body i st k := do
    let found ← header x k
    match found with
    | none => ok st
    | some info =>
      if info.span.start ≥ find.start then ok st else
        let next ← updated src x k find.key st
        let j ← i + 1#usize
        before_loop j src x find.parent find.start find.key next slot

private theorem siblings_eq (src : Slice U8) (x : SourceFile) (find : Search) (slot : Usize) :
    (siblings src x find slot).Unroll x find.parent slot := by
  intro i st
  simp only [siblings]
  rw [before_loop]
  rfl

private def pending (src : Source) (xs : Option (List Nat)) (pos : Nat)
    (all : List Full.Node) (_ : Usize) (st : Totals) (rest : List Full.Node) : Prop :=
  Full.Generics.before src xs pos st.view rest =
    Full.Generics.before src xs pos Full.Generics.empty all

theorem before_spec {find : Search} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x find.parent n)
    (valid : check_keys.Valid src find.key xs) :
    before src x find ⦃ r => r.view =
      Full.Generics.before (specSource src) xs find.start.val Full.Generics.empty
        (n.childrenAt "typeParameters") ⦄ := by
  rw [before]
  apply WP.spec_bind (roles.locate_spec (key := 19#usize) (role := "typeParameters")
    all incoming rfl)
  intro got found
  cases found with
  | none off =>
    rw [(Full.CheckView.absence _ _ off).1, Full.Generics.before_nil]
    exact (WP.spec_ok _).mpr rfl
  | @some slot pos =>
    refine ListLoop.correct (siblings src x find slot) all incoming pos
      (siblings_eq src x find slot)
      (pending (specSource src) xs find.start.val (n.childrenAt "typeParameters"))
      (fun r => r.view = Full.Generics.before (specSource src) xs find.start.val
        Full.Generics.empty (n.childrenAt "typeParameters"))
      ?_ ?_ 0#usize ⟨false, false⟩ rfl
    · intro i st eq
      unfold pending at eq
      rw [Full.Generics.before_nil] at eq
      exact (WP.spec_ok _).mpr eq
    · intro i st k v vs eq present room again
      unfold pending at eq
      rw [Full.Generics.before_next] at eq
      simp only [siblings]
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      have start : info.span.start.val = v.span.start := congrArg Span.start hdr.span
      dsimp only
      split
      next stop =>
        have ge : ¬ v.span.start < find.start.val := by rw [← start]; scalar_tac
        rw [ite_eq_right ge] at eq
        exact (WP.spec_ok _).mpr eq
      next early =>
        have lt : v.span.start < find.start.val := by rw [← start]; scalar_tac
        rw [ite_eq_left lt] at eq
        apply WP.spec_bind (updated_spec all present valid st)
        intro next updatedView
        step as ⟨j, move⟩
        apply again j next move
        unfold pending
        rwa [updatedView]

theorem finish_spec {span nameSpan : text.Span} {v : Full.Node}
    (all : Complete (specSource src) x) (incoming : At (specSource src) x h n)
    (hp : specSpan span = n.span) (hk : specSpan nameSpan = v.span) (st : Totals) :
    finish x h span nameSpan st ⦃ r => Found r (Full.Generics.finish n v st.view) ⦄ := by
  rw [finish]
  apply WP.spec_bind (has_spec (key := 84#usize) (role := "default") all incoming rfl)
  rintro _ rfl
  obtain ⟨defaulted, duplicate⟩ := st
  rw [Full.Generics.finish]
  have second (issue : Full.Generics.Answer) (same : issue = do
        guard duplicate
        return (⟨"duplicate", by decide⟩, v.span)) :
      (if duplicate then do
        let i ← marks.emit_duplicate nameSpan
        ok (some i)
      else ok none) ⦃ r => Found r issue ⦄ := by
    subst issue
    cases duplicate
    · exact (WP.spec_ok _).mpr .none
    · exact method_check.report_spec (marks.emit_duplicate_spec nameSpan _ hk)
  cases n.hasRole "default" <;> cases defaulted
  · exact second _ rfl
  · exact method_check.report_spec (marks.emit_required_spec span _ hp)
  · exact second _ rfl
  · exact second _ rfl

end seedbed_typescript.check.generic_parameter
