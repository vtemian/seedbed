import Proofs.TypeScript.Check.FullMetaName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.meta

open Spec.TypeScript
open parser.full check_stack check_view source_file

private theorem meta_eq (tag : Tag) : meta tag = ok (tag.view == .metaProperty) := by
  cases tag <;> rfl

private theorem exact_read {src : Slice U8} {x : SourceFile} {h : Handle}
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (span : text.Span)
    {kw : TokenKind} {key : Full.Node} {flags : Full.Flags}
    {good : kw ∈ [TokenKind.kwNew, .kwImport]}
    (seen : At (specSource src) x h
      (.mk (specSpan span) .metaProperty (.token kw good (.child key .nil)) flags)) :
    (do
      let k ← roles.read x h 4#usize
      match k with
      | none => empty
      | some hdr =>
        let t ← site.token x h
        match t with
        | some .KwImport => import_name src x s span hdr
        | some .KwNew => new_name src x s span hdr
        | _ => empty) ⦃ out => out.view = Full.MetaCheck.evaluate env.src (specSpan span)
          kw key (Full.CheckCursor.path fs) ⦄ := by
  rw [bytes]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all seen rfl)
  intro found rel
  change roles.Viewed found (some key) at rel
  cases rel with
  | some hdr =>
    apply WP.spec_bind (site.token_spec (role := "keywordToken") (k := kw) all seen rfl)
    rintro _ ⟨t, rfl, ht⟩
    have choices : t = .KwNew ∨ t = .KwImport := by
      rw [← ht] at good
      cases t <;> simp_all only [specTokenKind, List.mem_cons, List.not_mem_nil, or_false] <;>
        first | contradiction | simp
    rcases choices with rfl | rfl
    · rw [← ht]
      exact new_name_spec all path span hdr
    · rw [← ht]
      exact import_name_spec all path span hdr

theorem check_meta_check_using (src : Slice U8) {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (all : Complete (specSource src) x) (seen : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_meta_check src x h s ⦃ out => out.view =
      Full.MetaCheck.result env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_meta_check]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [meta_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  split
  next yes =>
    obtain ⟨s', kind, fs', flags⟩ := n
    change kind = .metaProperty at yes
    subst kind
    cases fs' with
    | token kw good rest =>
      cases rest with
      | child key tail =>
        cases tail
        have span : specSpan info.span = s' := hdr.span
        subst s'
        rw [Full.MetaCheck.present]
        exact exact_read all path env bytes info.span seen
  next no =>
    rw [Full.MetaCheck.absent env n _ no]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.meta
