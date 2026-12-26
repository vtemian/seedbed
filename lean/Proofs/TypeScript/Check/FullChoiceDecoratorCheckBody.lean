import Proofs.TypeScript.Check.FullDecoratorOwner
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.decorator_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem check_decorator_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_decorator_check src x h info s ⦃ r => Found r
      (Full.ChoiceDecoratorCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.decoratorIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_decorator_check, Full.Decorators.classifier]
  simp only [decorator_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .decorator with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (signatures.owner_spec path)
    intro got found
    generalize (Full.CheckCursor.path fs).head? = a at found ⊢
    cases a with
    | none =>
      cases found
      exact (WP.spec_ok _).mpr .none
    | some a =>
      change ChildView (specSource src) x got (some a.parent) at found
      cases found with
      | @some owner _ present =>
        apply WP.spec_bind (all.header present)
        rintro _ ⟨key, rfl, head⟩
        apply WP.spec_bind (summarize_spec all present info.span.start)
        intro st summary
        have pos : info.span.start.val = n.span.start := congrArg Span.start hdr.span
        rw [pos] at summary
        apply WP.spec_bind (signatures.has_spec (key := 21#usize) (role := "body")
          all present rfl)
        rintro _ rfl
        apply WP.spec_bind (class_parent_spec all path)
        rintro _ rfl
        simp only [allowed_eq, head.tag, Std.bind_ok, Option.bind_some, Full.Decorators.inspect,
          ← summary, Full.Decorators.done, State.view]
        split
        · exact consistent_spec all incoming bytes kind hdr.span st
        · exact placement_spec bytes kind head hdr.span

theorem check_decorator_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_decorator_check src x h info s ⦃ r => Found r
      (Full.ChoiceDecoratorCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_decorator_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.decorator_check
