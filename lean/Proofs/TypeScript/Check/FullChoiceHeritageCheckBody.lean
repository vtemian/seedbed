import Proofs.TypeScript.Check.FullHeritageClause
import Proofs.TypeScript.Check.FullHeritageElement
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.heritage_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem applied_eq (t : Tag) :
    applied t = ok (t.view == .expressionWithTypeArguments) := by
  cases t <;> rfl

theorem check_heritage_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_heritage_check src x h info s ⦃ r => Found r
      (Full.ChoiceHeritageCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.heritageIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_heritage_check, Full.Heritage.classifier]
  simp only [clause_eq, applied_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  by_cases on : n.kind = .heritageClause
  · simp only [on, ↓reduceIte]
    obtain ⟨span, k, fs', flags⟩ := n
    change k = .heritageClause at on
    subst k
    cases fs' with
    | token t ht rest =>
      cases rest with
      | many xs tail =>
        cases tail
        rw [Full.Heritage.clause]
        apply WP.spec_bind (signatures.owner_spec path)
        intro parent found
        generalize (Full.CheckCursor.path fs).head? = a at found ⊢
        cases a with
        | none =>
          cases found
          exact (WP.spec_ok _).mpr .none
        | some ancestor =>
          cases found with
          | @some owner _ atParent =>
            apply WP.spec_bind (keyword_spec all incoming hdr.tag)
            rintro _ rfl
            let current := Lead.mk h info.span.start (t == .kwExtends)
            have finish := clause_spec (lead := current) (xs := xs)
              all incoming bytes kind rfl rfl atParent
            have head : info.span.start.val = span.start := congrArg Span.start hdr.span
            simp only [current, head] at finish
            exact finish
  · simp only [on, ↓reduceIte]
    by_cases applies : n.kind = .expressionWithTypeArguments
    · simp only [applies, ↓reduceIte]
      exact element_spec all incoming path bytes kind applies hdr.span
    · simp only [applies, ↓reduceIte]
      exact (WP.spec_ok _).mpr .none

theorem check_heritage_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_heritage_check src x h info s ⦃ r => Found r
      (Full.ChoiceHeritageCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_heritage_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.heritage_check
