import Proofs.TypeScript.Parser.FullCheckSuite
import Proofs.TypeScript.Check.FullTupleResult
import Spec.TypeScript.Full.CheckTupleRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript check_stack

theorem tuples_spec {env : Full.CheckEnv} {v : Full.Visit} {hits : check.tuple.Hits}
    (rel : hits.Rel env v) :
    Implements env v Full.TupleCheck.group (tuples hits) := by
  have a : TUPLE_REQUIRED.val = 187 := by unfold TUPLE_REQUIRED; rfl
  have b : TUPLE_REPEATED_REST.val = 188 := by unfold TUPLE_REPEATED_REST; rfl
  have c : TUPLE_OPTIONAL_AFTER_REST.val = 189 := by unfold TUPLE_OPTIONAL_AFTER_REST; rfl
  have d : TUPLE_OPTIONAL_REST.val = 190 := by unfold TUPLE_OPTIONAL_REST; rfl
  have e : TUPLE_TRAILING_OPTIONAL.val = 191 := by unfold TUPLE_TRAILING_OPTIONAL; rfl
  have f : TUPLE_MISPLACED_REST.val = 192 := by unfold TUPLE_MISPLACED_REST; rfl
  obtain ⟨ra, rb, rc, rd, re, rf⟩ := rel
  have sa := @record_slot env v TUPLE_REQUIRED Full.TupleCheck.required _
    (by rw [a]; exact Full.TupleCheck.required_index) ra
  have sb := @record_slot env v TUPLE_REPEATED_REST Full.TupleCheck.repeated _
    (by rw [b]; exact Full.TupleCheck.repeated_index) rb
  have sc := @record_slot env v TUPLE_OPTIONAL_AFTER_REST Full.TupleCheck.afterRest _
    (by rw [c]; exact Full.TupleCheck.after_index) rc
  have sd := @record_slot env v TUPLE_OPTIONAL_REST Full.TupleCheck.optional _
    (by rw [d]; exact Full.TupleCheck.optional_index) rd
  have se := @record_slot env v TUPLE_TRAILING_OPTIONAL Full.TupleCheck.trailing _
    (by rw [e]; exact Full.TupleCheck.trailing_index) re
  have sf := @record_slot env v TUPLE_MISPLACED_REST Full.TupleCheck.misplaced _
    (by rw [f]; exact Full.TupleCheck.misplaced_index) rf
  intro best answer prior
  have combined := (sa.append (sb.append (sc.append (sd.append (se.append sf))))) prior
  rw [a, b, c, d, e, f] at combined
  rw [tuples]
  exact combined

end seedbed_typescript.parser.full.checked
