import Proofs.TypeScript.Check.FullFlowWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.flow

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

theorem ambient_eq {info : Header} {n : Full.Node} (hdr : HeaderRel info n) :
    info.flags.ambient = n.flags.ambient := congrArg Full.Flags.ambient hdr.flags

private theorem throwing_eq (t : Tag) : throwing t = ok (t.view == .throwStatement) := by
  cases t <;> rfl

private theorem identifier_eq (t : Tag) : identifier t = ok (t.view == .identifier) := by
  cases t <;> rfl

theorem check_throw_using {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src x) (node : At src x h n) (env : Full.CheckEnv)
    (path : List Full.Ancestor) :
    check_throw x h ⦃ r => r.map specSpan = Full.AbruptCheck.lineBreak.run env ⟨n, path⟩ ⦄ := by
  rw [check_throw, Full.AbruptCheck.lineBreak_run]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [throwing_eq, hdr.tag, ambient_eq hdr, Std.bind_ok]
  by_cases on : n.kind = .throwStatement
  · cases active : n.flags.ambient with
    | true =>
      simp only [on, beq_self_eq_true, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [on, beq_self_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      apply WP.spec_bind (at_spec (k := 0#usize) (role := "expression") all node (by rw [on]; rfl))
      intro got rel
      generalize n.atRole "expression" = expr at rel ⊢
      cases rel with
      | none => exact (WP.spec_ok _).mpr rfl
      | @some _ v present =>
        apply WP.spec_bind (all.header present)
        rintro _ ⟨value, rfl, valid⟩
        simp only [identifier_eq, valid.tag, Std.bind_ok, Option.bind_some,
          Full.AbruptCheck.missing, ← valid.span, specSpan]
        cases v.kind == .identifier with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          simp only [Bool.true_and, ↓reduceIte, beq_iff_eq]
          by_cases same : value.span.start = value.span.stop
          · simp [specSpan, same, WP.spec_ok]
          · have diff : value.span.start.val ≠ value.span.stop.val := by scalar_tac
            simp [same, diff, WP.spec_ok]
  · have off : (n.kind == .throwStatement) = false := by simp [on]
    simp only [off, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.flow
