import Proofs.TypeScript.Parser.FullPragmaRead
import Proofs.TypeScript.Lexical.Trivia
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma

open Spec.TypeScript

private theorem remember_spec (entries : alloc.vec.Vec Directive) (e : Option Directive)
    (room : entries.val.length < Usize.max) :
    remember entries e ⦃ acc => acc.val = entries.val ++ e.toList ⦄ := by
  cases e with
  | none => simp [remember]
  | some d => exact alloc.vec.Vec.push_spec entries d room

private theorem collect_loop_spec (src : Slice U8) (entries : alloc.vec.Vec Directive) (pos : Usize)
    (bound : entries.val.length ≤ pos.val) :
    collect_loop pos src entries ⦃ xs =>
      xs.val.map Directive.view = entries.val.map Directive.view ++ Full.directives (specSource src) pos.val ⦄ := by
  unfold collect_loop
  step as ⟨entry, he⟩
  rw [Full.directives_step, ← he]
  cases entry with
  | Err => simp [specLex]
  | Ok current =>
    cases current with
    | none => simp [specLex]
    | some t =>
      have scan : Initial.triviaStep (specSource src) pos.val = .ok (some (specTrivia t)) := he.symm
      obtain ⟨start, lo, hi⟩ := Initial.triviaStep_progress scan
      change pos.val < t.span.stop.val at lo
      change t.span.stop.val ≤ (specSource src).length at hi
      have low : t.span.start.val ≤ t.span.stop.val := by
        change t.span.start.val = pos.val at start
        rw [start]
        exact lo.le
      have room : entries.val.length < Usize.max :=
        by scalar_tac
      step with read_spec src t low hi as ⟨d, hd⟩
      step with remember_spec entries d room as ⟨acc, ha⟩
      have next : acc.val.length ≤ t.span.stop.val := by
        cases d <;> simp [ha] <;> scalar_tac
      apply WP.spec_mono (collect_loop_spec src acc t.span.stop next)
      intro xs hx
      simp only [hx, ha, specLex, Option.map_some, List.map_append, List.append_assoc, ← hd]
      cases d <;> rfl
termination_by (specSource src).length - pos.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lo hi) lo

theorem collect_spec (src : Slice U8) :
    collect src ⦃ entries => entries.val.map Directive.view = Full.directives (specSource src) 0 ⦄ := by
  unfold collect
  apply WP.spec_mono (collect_loop_spec src _ _ (Nat.zero_le _))
  intro xs h
  exact h

end seedbed_typescript.parser.full.pragma
