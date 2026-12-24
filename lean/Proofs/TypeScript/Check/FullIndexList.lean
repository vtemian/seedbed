import Proofs.TypeScript.Check.FullIndexParameter
import Spec.TypeScript.Full.CheckIndexRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.index

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

structure Report.Rel (hit : Report) (d : Full.IndexCheck.Report) : Prop where
  problem : Diagnostic hit.problem d.problem
  comma : Winner hit.comma (d.comma.map Full.IndexCheck.commaIssue)

variable {src : Source} {file : SourceFile} {h : Handle} {n : Full.Node}

private theorem comma_span {start stop : Usize} {s : Span} (eq : stop.val = s.stop)
    (lo : start.val = s.stop - 1) :
    Winner (some ⟨202#usize, ⟨start, stop⟩⟩)
      (some (Full.IndexCheck.commaIssue ⟨s.stop - 1, s.stop⟩)) := by
  apply Winner.some
  exact ⟨rfl, by simp only [specSpan, eq, lo, Full.IndexCheck.commaIssue], Full.IndexCheck.comma_key⟩

private theorem trailing_spec (list : ListMeta) (xs : Initial.Items Full.Node)
    (span : specSpan list.span = xs.span) (count : list.count.val = xs.values.length)
    (last : list.trailing_comma = xs.trailingComma) :
    trailing list ⦃ r => Winner r ((Full.IndexCheck.trailing xs).map Full.IndexCheck.commaIssue) ⦄ := by
  rw [trailing, Full.IndexCheck.trailing]
  split
  next one =>
    have size : xs.values.length = 1 := by scalar_tac
    rw [size, beq_self_eq_true, Bool.true_and, ← last]
    cases list.trailing_comma
    · exact (WP.spec_ok _).mpr .none
    have eq : list.span.stop.val = xs.span.stop := congrArg Span.stop span
    simp only [ite_true]
    split
    · exact (WP.spec_ok _).mpr (comma_span (start := 0#usize) eq (by scalar_tac))
    · step as ⟨start, hs⟩
      exact comma_span (start := start) eq (by scalar_tac)
  next many =>
    have ne : xs.values.length ≠ 1 := by scalar_tac
    rw [beq_eq_false_iff_ne.mpr ne, Bool.false_and]
    exact (WP.spec_ok _).mpr .none

theorem parameters_spec (all : Complete src file) (incoming : At src file h n)
    (on : n.kind = .indexSignature) (s : text.Span) (owner : specSpan s = n.span)
    (list : ListMeta) (xs : Initial.Items Full.Node)
    (children : n.childrenAt "parameters" = xs.values)
    (span : specSpan list.span = xs.span) (count : list.count.val = xs.values.length)
    (last : list.trailing_comma = xs.trailingComma) :
    parameters file h s list ⦃ r =>
      r.Rel ⟨Full.IndexCheck.checkList n xs, Full.IndexCheck.trailing xs⟩ ⦄ := by
  have pick := at_spec (k := 1#usize) (role := "parameters") all incoming (by rw [on]; rfl)
  rw [Full.CheckView.atRole_eq, children] at pick
  rw [parameters, Full.IndexCheck.checkList]
  apply WP.spec_bind pick
  intro got rel
  generalize xs.values.head? = firstParam at rel ⊢
  cases rel with
  | none =>
    simp only [Std.bind_ok]
    apply WP.spec_bind (trailing_spec list xs span count last)
    intro comma correct
    exact (WP.spec_ok _).mpr ⟨.some rfl owner, correct⟩
  | some present =>
    simp only [Std.bind_assoc, Std.bind_ok]
    have inspect := parameter_spec all incoming on present list.count
    rw [count] at inspect
    apply WP.spec_bind inspect
    intro problem problemOk
    apply WP.spec_bind (trailing_spec list xs span count last)
    intro comma correct
    exact (WP.spec_ok _).mpr ⟨problemOk, correct⟩

end seedbed_typescript.check.index
