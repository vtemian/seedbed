import Proofs.TypeScript.Check.FullSuperSearch
import Proofs.TypeScript.Check.FullMeta
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.super_check

open Spec.TypeScript
open parser.full check_stack check_view source_file

structure Hits.Rel (hits : Hits) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  computed : hits.computed.map specSpan = Full.SuperCheck.computed.run env v
  call : hits.call.map specSpan = Full.SuperCheck.call.run env v
  member : hits.member.map specSpan = Full.SuperCheck.member.run env v
  base : hits.base.map specSpan = Full.SuperCheck.base.run env v

private theorem slots_spec (env : Full.CheckEnv) (n : Full.Node) (path : List Full.Ancestor)
    (issue : Option Fault) (s : text.Span)
    (eq : issue.map Fault.view = Full.SuperCheck.selected n path)
    (span : issue.isSome → specSpan s = n.span) :
    slots issue s ⦃ r => r.Rel env ⟨n, path⟩ ⦄ := by
  have computed := Full.SuperCheck.range_eq env ⟨n, path⟩ ⟨"computed", by decide⟩
  have call := Full.SuperCheck.range_eq env ⟨n, path⟩ ⟨"call", by decide⟩
  have member := Full.SuperCheck.range_eq env ⟨n, path⟩ ⟨"member", by decide⟩
  have base := Full.SuperCheck.range_eq env ⟨n, path⟩ ⟨"base", by decide⟩
  simp only [← eq] at computed call member base
  cases issue with
  | none => exact (WP.spec_ok _).mpr ⟨computed.symm, call.symm, member.symm, base.symm⟩
  | some fault =>
    have hs := span rfl
    rw [← hs] at computed call member base
    cases fault <;> exact (WP.spec_ok _).mpr ⟨computed.symm, call.symm, member.symm, base.symm⟩

private theorem keyword_eq (t : Tag) : keyword t = ok (t.view == .superKeyword) := by
  cases t <;> rfl

theorem check_super_check_using {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (all : Complete src x) (seen : At src x h n) (path : (projection src x).Path s fs)
    (env : Full.CheckEnv) :
    check_super_check x h s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_super_check]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [keyword_eq, hdr.tag, Std.bind_ok]
  cases eq : n.kind == .superKeyword with
  | true =>
    apply WP.spec_bind (meta.called_spec all path)
    rintro _ rfl
    apply WP.spec_bind (search_spec all path (Full.MetaCheck.called (Full.CheckCursor.path fs)))
    intro issue found
    exact slots_spec env n _ issue info.span (by rw [Full.SuperCheck.selected, eq]; exact found)
      (fun _ => hdr.span)
  | false =>
    apply slots_spec env n _ none info.span
    · rw [Full.SuperCheck.selected, eq]
      rfl
    · intro impossible
      contradiction

end seedbed_typescript.check.super_check
