import Proofs.TypeScript.Check.FullOperatorPath
import Proofs.TypeScript.Check.FullOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operator

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

open Full.OperatorCheck hiding candidate deletion deleted outside

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem non_property (tag : Tag) :
    candidate tag false = ok (Full.OperatorCheck.candidate false tag.view) := by
  cases tag <;> simp only [candidate, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem property (tag : Tag) :
    candidate tag true = ok (Full.OperatorCheck.candidate true tag.view) := by
  cases tag <;> simp only [candidate, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem candidate_eq (tag : Tag) (priv : Bool) :
    candidate tag priv = ok (Full.OperatorCheck.candidate priv tag.view) := by
  cases priv
  · exact non_property tag
  · exact property tag

private theorem private_name_eq (tag : Tag) :
    private_name tag = ok (tag.view == .privateIdentifier) := by
  cases tag <;> rfl

private theorem private_key_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (on : n.kind = .propertyAccessExpression) :
    private_key x h ⦃ r => r = privateName n ⦄ := by
  rw [private_key, privateName]
  apply WP.spec_bind (at_spec (k := 2#usize) (role := "name") all incoming (by rw [on]; rfl))
  intro item view
  generalize n.atRole "name" = key at view ⊢
  cases view with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [private_name_eq, hdr.tag]
    exact (WP.spec_ok _).mpr rfl

theorem deletion_spec (src : Slice U8) (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (priv : Bool) :
    deletion src x (h, info.tag) s priv ⦃ r => r.map specSpan =
      (Full.OperatorCheck.deletion priv).run env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [deletion, deletion_run]
  have test : candidate info.tag priv ⦃ r => r = Full.OperatorCheck.candidate priv n.kind ⦄ := by
    rw [candidate_eq, hdr.tag, WP.spec_ok]
  apply WP.spec_bind test
  rintro _ rfl
  split
  next admissible =>
    apply WP.spec_bind (outside_spec all path)
    intro parent view
    simp only [deleted_eq, view, Std.bind_ok, Full.OperatorCheck.deleted]
    split
    next active =>
      simp only [active, ↓reduceIte]
      have valid := operand.span_spec src all incoming env bytes kind
      cases priv with
      | false => exact valid
      | true =>
        have on : n.kind = .propertyAccessExpression := by
          simpa using (Bool.and_eq_true_iff.mp admissible).2
        apply WP.spec_bind (private_key_spec (src := src) all incoming on)
        intro yes test
        rw [test, selected]
        cases privateName n
        · exact (WP.spec_ok _).mpr rfl
        · exact valid
    next inactive =>
      simp only [inactive]
      exact (WP.spec_ok _).mpr rfl
  next => exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.operator
