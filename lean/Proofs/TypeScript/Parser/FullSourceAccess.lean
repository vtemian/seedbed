import Proofs.TypeScript.Parser.FullSourceMeaning
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.source_file

open Spec.TypeScript

variable {src : Source} {kind : file.FileKind} {x : SourceFile}
  {f : Full.SourceFile src kind.spec}

theorem SourceFile.Valid.root_spec (h : x.Valid src kind f) :
    x.kind = ok kind ∧
    (x.span ⦃ r => specSpan r = ⟨0, src.length⟩ ⦄) ∧
    (x.statements ⦃ list => ItemsRel src x.parser list
      ⟨⟨0, f.selected.stop⟩, f.statements, false⟩ f.selected.stop ⦄) ∧
    (x.eof ⦃ last => specSpan last = f.selected.eof.span ⦄) := by
  exact ⟨congrArg ok h.fileKind, (WP.spec_ok _).mpr h.span,
    (WP.spec_ok _).mpr h.statements, (WP.spec_ok _).mpr h.eof⟩

theorem SourceFile.Valid.flags_spec (h : x.Valid src kind f) :
    x.possibly_contains_dynamic_import = ok (Full.sourceHints f.first).dynamic ∧
    x.possibly_contains_import_meta = ok (Full.sourceHints f.first).importMeta := by
  rw [← h.hints]
  exact ⟨rfl, rfl⟩

theorem SourceFile.Valid.indicator_spec (h : x.Valid src kind f) :
    (x.indicator ⦃ r => resolveOptional (decode src x.parser.nodes.val) r = some f.indicator ⦄) ∧
    (x.«module» ⦃ r => Full.indicatorBody.run kind.spec src = some r.choice ⦄) ∧
    (x.reparse ⦃ r => Full.reparseBody.run kind.spec src = r.map file_operation.Reparse.choice ⦄) ∧
    x.reparsed = ok (Full.needsReparse f.first) :=
  ⟨(WP.spec_ok _).mpr h.indicator, (WP.spec_ok _).mpr h.moduleLabel,
    (WP.spec_ok _).mpr h.reparseLabel, congrArg ok h.reparsed⟩

theorem SourceFile.node_spec (out : SourceFile) (id : NodeId) :
    out.node id ⦃ r => r = out.parser.nodes.val[id.val]? ⦄ :=
  Parser.node_spec out.parser id

theorem SourceFile.state_spec (out : SourceFile) : out.state = ok out.parser := rfl

theorem SourceFile.Valid.trace_spec (h : x.Valid src kind f) :
    x.trace ⦃ t => t.Valid ∧ t.tokens.map specToken = f.trace.tokens ∧
      Spec.TypeScript.rebuild src (t.tokens.map specToken) = src ⦄ :=
  (WP.spec_ok _).mpr ⟨h.log, h.tokens, h.rebuild⟩

theorem SourceFile.Valid.token_spec (h : x.Valid src kind f) (i : Usize) :
    (do let t ← x.trace; t.token i) ⦃ tok => tok.map specToken = f.trace.tokens[i.val]? ⦄ := by
  change x.parser.log.token i ⦃ tok => tok.map specToken = f.trace.tokens[i.val]? ⦄
  apply WP.spec_mono (trace.Trace.trace_token_spec _ i h.log)
  intro tok eq
  rw [eq, ← h.tokens, List.getElem?_map]

end seedbed_typescript.parser.full.source_file
