import Proofs.TypeScript.Check.FullPredicateWalk
import Proofs.TypeScript.Check.FullChoiceReceiverCheckBody
import Proofs.TypeScript.Check.FullChoicePredicateCheckMarks
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.predicate_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open predicate_walk (binding_spec)

abbrev Found := Reports Full.ChoicePredicateCheck.group

def State.view : State → Full.Predicate.State
  | .Looking bound => .looking bound
  | .Clear => .clear
  | .Rest s last => .rest (specSpan s) last

theorem stop_spec (s : text.Span) (state : State) :
    stop s state ⦃ r => Found r (Full.Predicate.stop (specSpan s) state.view) ⦄ := by
  rw [stop.eq_def]
  cases state with
  | Looking bound =>
    cases bound
    · exact method_check.report_spec (marks.emit_missing_spec s _ rfl)
    · exact method_check.report_spec (marks.emit_binding_spec s _ rfl)
  | Clear => exact (WP.spec_ok _).mpr .none
  | Rest start last =>
    cases last
    · exact (WP.spec_ok _).mpr .none
    · exact method_check.report_spec (marks.emit_rest_spec s _ rfl)

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {key : check_keys.Key} {xs : List Nat}

private theorem direct_spec (all : Complete (specSource src) x) (read : key.Reads src xs)
    (node : At (specSource src) x h n) :
    direct src x key h ⦃ r => r = Full.Predicate.direct (specSource src) xs n ⦄ := by
  rw [direct, Full.Predicate.direct]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = answer at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | some hdr => exact predicate_walk.matches_spec read hdr

private theorem advance_spec (all : Complete (specSource src) x) (read : key.Reads src xs)
    (node : At (specSource src) x h n) (st : State) :
    advance src x key st h ⦃ r => r.view =
      Full.Predicate.advance (specSource src) xs st.view n ⦄ := by
  rw [advance.eq_def]
  cases st with
  | Clear => exact (WP.spec_ok _).mpr rfl
  | Rest span prior =>
    apply WP.spec_bind (all.header node)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (receiver_check.placed_spec info.span span)
    rintro _ rfl
    rw [hdr.span]
    exact (WP.spec_ok _).mpr rfl
  | Looking bound =>
    apply WP.spec_bind (direct_spec all read node)
    rintro _ rfl
    simp only [Full.Predicate.advance, State.view]
    cases Full.Predicate.direct (specSource src) xs n with
    | true =>
      apply WP.spec_bind (signatures.has_spec (key := 3#usize) (role := "dotDotDotToken")
        all node rfl)
      rintro _ rfl
      cases n.hasRole "dotDotDotToken" with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        apply WP.spec_bind (all.header node)
        rintro _ ⟨info, rfl, hdr⟩
        exact (WP.spec_ok (State.Rest info.span true)).mpr (congrArg
          (fun s => Full.Predicate.State.rest s true) hdr.span)
    | false =>
      cases bound
      · apply WP.spec_bind (binding_spec all read node)
        rintro _ rfl
        exact (WP.spec_ok _).mpr rfl
      · exact (WP.spec_ok _).mpr rfl

private def scanLoop (src : Slice U8) (x : SourceFile) (key : check_keys.Key)
    (h : Handle) (slot : Usize) : ListLoop State State where
  run i st := resolve_loop i src x key h st slot
  done _ st := ok st
  body i st k := do
    let next ← advance src x key st k
    let j ← i + 1#usize
    resolve_loop j src x key h next slot

private theorem unroll (src : Slice U8) (x : SourceFile) (key : check_keys.Key)
    (h : Handle) (slot : Usize) : (scanLoop src x key h slot).Unroll x h slot := by
  intro i st
  simp only [scanLoop]
  rw [resolve_loop]
  rfl

theorem resolve_spec (all : Complete (specSource src) x) (read : key.Reads src xs)
    (node : At (specSource src) x h n) (span : Span) :
    resolve src x key h ⦃ r => Full.Predicate.stop span r.view =
      Full.Predicate.resolve (specSource src) xs span (.looking false)
        (n.childrenAt "parameters") ⦄ := by
  rw [resolve]
  apply WP.spec_bind (roles.locate_spec (key := 20#usize) (role := "parameters")
    all node rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1, Full.Predicate.nil]
    exact (WP.spec_ok _).mpr rfl
  | @some slot pos =>
    let goal := Full.Predicate.resolve (specSource src) xs span (.looking false)
      (n.childrenAt "parameters")
    refine ListLoop.correct (scanLoop src x key h slot) all node pos (unroll src x key h slot)
      (fun _ st ps => Full.Predicate.resolve (specSource src) xs span st.view ps = goal)
      (fun r => Full.Predicate.stop span r.view = goal) ?_ ?_ 0#usize (.Looking false) rfl
    · intro i st eq
      rw [Full.Predicate.nil] at eq
      exact (WP.spec_ok _).mpr eq
    · intro i st k v vs eq present room again
      rw [Full.Predicate.cons] at eq
      simp only [scanLoop]
      apply WP.spec_bind (advance_spec all read present st)
      intro next updated
      step as ⟨j, move⟩
      exact again j next move (by
        change Full.Predicate.resolve (specSource src) xs span next.view vs = goal
        rwa [updated])

end seedbed_typescript.check.predicate_check
