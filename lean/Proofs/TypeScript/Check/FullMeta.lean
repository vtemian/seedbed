import Proofs.TypeScript.Check.FullMetaName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.meta

open Spec.TypeScript
open parser.full check_stack check_view source_file

private theorem meta_eq (tag : Tag) : «meta» tag = ok (tag.view == .metaProperty) := by
  cases tag <;> rfl

private theorem meta_tokens {t : token.TokenKind} {kw : TokenKind}
    (ht : specTokenKind t = kw) (good : kw ∈ [TokenKind.kwNew, .kwImport]) :
    t = .KwNew ∨ t = .KwImport := by
  subst kw
  cases t <;> simp [specTokenKind] at good ⊢

theorem check_meta_check_using (src : Slice U8) {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (all : Complete (specSource src) x) (seen : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_meta_check src x h s ⦃ out => out.view =
      Full.MetaCheck.result env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_meta_check.eq_def]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  dsimp only
  rw [meta_eq, hdr.tag, Std.bind_ok]
  split
  next yes =>
    rw [beq_iff_eq] at yes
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
        rw [bytes]
        apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all seen rfl)
        intro found rel
        change roles.Viewed found (some key) at rel
        cases rel with
        | some nameHdr =>
          apply WP.spec_bind (site.token_spec (role := "keywordToken") (k := kw) all seen rfl)
          rintro _ ⟨t, rfl, ht⟩
          rcases meta_tokens ht good with rfl | rfl
          · rw [← ht]
            exact new_name_spec all path info.span nameHdr
          · rw [← ht]
            exact import_name_spec all path info.span nameHdr
  next no =>
    rw [beq_iff_eq] at no
    rw [Full.MetaCheck.absent env n _ no]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.meta
