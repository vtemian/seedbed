import Proofs.TypeScript.Parser.FullPragmaEmit
import Spec.TypeScript.Full.SourceFile
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma

open Spec.TypeScript

theorem issues_spec (src : Slice U8) :
    issues src ⦃ r => r.val.map PragmaIssue.view =
      Full.pragmaIssues (Full.filePragmas (specSource src)) ⦄ := by
  unfold issues
  step with collect_spec src as ⟨entries, he⟩
  let xs := alloc.vec.Vec.deref entries
  have deref : xs.val = entries.val := by simp [xs, alloc.vec.Vec.deref]
  step with modules_first_spec xs as ⟨m, hm⟩
  have both := Full.directiveIssues_size (xs.val.map Directive.view) m false false
  have fit : (xs.val.map Directive.view).length ≤ Usize.max := by rw [List.length_map]; scalar_tac
  have total := both.trans fit
  have bound : (Full.directiveIssues m false (xs.val.map Directive.view)).length ≤ Usize.max :=
    (Nat.le_add_right _ _).trans total
  step with emit_spec xs m (alloc.vec.Vec.new PragmaIssue) (by simpa using bound) as ⟨out, ho⟩
  have count : out.val.length = (Full.directiveIssues m false (xs.val.map Directive.view)).length := by
    simpa using congrArg List.length ho
  apply WP.spec_mono (emit_spec xs (!m) out (by rw [count]; exact total))
  intro result eq
  rw [eq, ho, ← Full.directives_eq, Full.orderedIssues, ← he, ← deref, ← hm]
  rfl

theorem first_spec (src : Slice U8) :
    first src ⦃ issue => issue.map PragmaIssue.view =
      (Full.pragmaIssues (Full.filePragmas (specSource src))).head? ⦄ := by
  unfold first
  step with issues_spec src as ⟨xs, eq⟩
  rw [← eq, List.head?_map]
  simp only [alloc.vec.Vec.is_empty, Std.bind_ok]
  split
  · have nil : xs.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    simp [nil]
  · have hi : 0 < xs.val.length := by scalar_tac
    step as ⟨x, hx⟩
    rw [show xs.val = x :: xs.val.drop 1 by rw [hx]; exact List.drop_eq_getElem_cons hi]
    rfl

def AfterRead {src : Source} {kind : Spec.TypeScript.FileKind}
    (issue : Option PragmaIssue) (file : Full.SourceFile src kind) : Except Full.FileError (Full.SourceFile src kind) :=
  match issue with
  | none => .ok file
  | some e => .error (.inr e.view)

theorem parse_file_spec (src : Slice U8) {kind : Spec.TypeScript.FileKind}
    {file : Full.SourceFile (specSource src) kind}
    (read : Full.readSourceFile (specSource src) kind = .ok file) :
    first src ⦃ issue => AfterRead issue file = Full.parseFile (specSource src) kind ⦄ := by
  apply WP.spec_mono (first_spec src)
  intro issue eq
  rw [Full.parseFile, read]
  cases issue <;> cases h : Full.pragmaIssues (Full.filePragmas (specSource src)) <;>
    simp_all [AfterRead]

end seedbed_typescript.parser.full.pragma
