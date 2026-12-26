import Proofs.TypeScript.Check.FullIndexList
import Proofs.TypeScript.Parser.FullCheckComplete
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.index

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

theorem check_index_check_using {src : Source} {file : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src file) (incoming : At src file h n) {info : Header} (hdr : HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection src file).Path s fs) :
    check_index_check file h info s ⦃ d => d.Rel (Full.IndexCheck.result ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  rw [check_index_check, Full.IndexCheck.result]
  simp only [signature_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  split
  next on =>
    apply WP.spec_bind (in_class_spec all path)
    rintro _ rfl
    apply WP.spec_bind (bad_spec all incoming (.Owner _))
    intro got found
    simp only [Policy.view, Full.IndexCheck.inClass] at found ⊢
    generalize Full.IndexCheck.bad n (.owner ((Full.CheckCursor.path fs).head?.any
      (·.parent.kind.classLike))) = rejectedMod at found ⊢
    cases found with
    | @some m v marked =>
      simp only [decorator_eq, marked.tag, Std.bind_ok, Full.IndexCheck.owner]
      rw [show (v.kind != .decorator) = !(v.kind == .decorator) from rfl]
      cases v.kind == .decorator
      · exact (WP.spec_ok _).mpr ⟨.some rfl marked.span, .none⟩
      · exact (WP.spec_ok _).mpr ⟨.none, .none⟩
    | none =>
      apply WP.spec_bind (many_spec (k := 1#usize) (role := "parameters") all incoming
        (by rw [on]; rfl))
      rintro _ ⟨list, xs, rfl, hit, seq, span, count, last⟩
      rw [hit]
      rw [seq] at count
      exact parameters_spec all incoming on info.span hdr.span list xs seq span count last
  next => exact (WP.spec_ok _).mpr ⟨.none, .none⟩

theorem check_index_check_spec {src : Source} {file : SourceFile} {kind : parser.full.file.FileKind}
    {f : Full.SourceFile src kind.spec} (valid : file.Valid src kind f)
    {h : Handle} {n : Full.Node} (incoming : At src file h n)
    {info : Header} (hdr : HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame} (path : (projection src file).Path s fs) :
    check_index_check file h info s ⦃ d => d.Rel (Full.IndexCheck.result ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_index_check_using (complete_file valid) incoming hdr path

end seedbed_typescript.check.index
