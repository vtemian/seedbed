import Proofs.TypeScript.Parser.FullSourceMeaning
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.source_file

open Spec.TypeScript

private theorem finish_spec (src : Slice U8) (table : file_module.Table)
    (selected : file_reparse.Selected) (hints : file_hints.Hints)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (parsed : Full.parseFile (specSource src) kind.spec = .ok f)
    (valid : selected.Valid (specSource src) kind f)
    (seen : file_module.Scanned (specSource src) selected.state table)
    (flags : hints.view = Full.sourceHints f.first) :
    finish src table selected hints ⦃ x => x.Valid (specSource src) kind f ⦄ := by
  unfold finish
  apply WP.spec_bind (file_module.from_table_spec src selected valid parsed seen)
  rintro ⟨label, id⟩ ⟨choice, resolved⟩
  step with file_operation.parse_reparse_module_spec src selected valid parsed as ⟨decision, eq⟩
  rw [valid.reparsed_spec, Std.bind_ok, WP.spec_ok]
  refine ⟨valid.fileKind, valid.mode, ?_, valid.statements, valid.eof.symm, flags, resolved,
    choice, eq, rfl, valid.log, valid.trace⟩
  simp [specSpan, specSource]

private theorem publish_spec (one : file_hints.ItemSpec) (src : Slice U8)
    (selected : file_reparse.Selected) (d : Usize)
    {kind : file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (h32 : U32.max < Usize.max) (parsed : Full.parseFile (specSource src) kind.spec = .ok f)
    (valid : selected.Valid (specSource src) kind f) :
    publish src selected d ⦃ r => SourcePost (specSource src) kind d.val r ⦄ := by
  have eq := valid.fileKind
  subst kind
  unfold publish
  step with file_module.scan_spec file_module.inspect_spec file_module.inspect_total src selected.state
    as ⟨t, seen⟩
  rw [file_reparse.first_trace_spec, Std.bind_ok]
  let first : file_hints.Batch :=
    ⟨selected.kind, file_reparse.priorLog selected, alloc.vec.Vec.deref selected.first⟩
  have entries : file.Entries (specSource src) {selected.state with log := first.log}
      first.entries.val f.first := by
    simpa [first, alloc.vec.Vec.deref] using valid.entries
  apply WP.spec_bind (file_hints.fold_spec one src first t d (s := selected.state)
    h32 seen valid.original entries)
  intro result post
  cases result with
  | Err error => exact (WP.spec_ok _).mpr (.inr (.inl ⟨f, parsed, post⟩))
  | Ok hints =>
    step with finish_spec src t selected hints parsed valid seen post as ⟨x, h⟩
    exact (WP.spec_ok _).mpr (h.accept parsed)

theorem parse_source_file_using (one : file_hints.ItemSpec) (src : Slice U8)
    (kind : file.FileKind) (depth : Usize) (h32 : U32.max < Usize.max) :
    parse_source_file src kind depth ⦃ r => SourcePost (specSource src) kind depth.val r ⦄ := by
  unfold parse_source_file
  apply WP.spec_bind (file_operation.accepted_spec src kind depth h32)
  intro result post
  cases result with
  | Err why => exact (WP.spec_ok _).mpr (reject post)
  | Ok selected =>
    obtain ⟨f, parsed, valid⟩ := post
    exact publish_spec one src selected depth h32 parsed valid

end seedbed_typescript.parser.full.source_file
