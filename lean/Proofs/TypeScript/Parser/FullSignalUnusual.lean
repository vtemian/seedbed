import Proofs.TypeScript.Parser.FullSignalFamily
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

private theorem import_type_reuse {src : Source} {n : Full.Node}
    {fs : Full.Fields Full.Node Full.Kind.importType.layout} (el : importOfFields n = some fs)
    (span : Span) (flags : Full.Flags) :
    Full.FileSignal.inspect src (.mk span .importType fs flags) =
      ⟨{ (Full.FileSignal.inspect src n).tree with possible := false }, .empty, .plain,
        flags.awaitContext, true, false, false⟩ := by
  obtain ⟨_, k, fields, _⟩ := n
  cases k <;> try contradiction
  cases fields
  rename_i a xs
  cases xs
  rename_i b ys
  cases ys
  rename_i c zs
  cases zs
  rename_i d ws
  cases ws
  rename_i e rem
  cases rem
  cases el
  erw [inspect_mk, inspect_mk]
  rfl

private theorem loop_reuse {src : Source} {n : Full.Node}
    {p : Full.Fields Full.Node Full.Kind.variableDeclarationList.layout × Full.Flags}
    (el : loopList n = some p) (span : Span) (b : Bool) :
    Full.FileSignal.inspect src (.mk span .variableDeclarationList p.1 {p.2 with disallowIn := b}) =
      Full.FileSignal.inspect src n := by
  obtain ⟨_, k, _, _⟩ := n
  cases k <;> try contradiction
  cases el
  erw [inspect_mk, inspect_mk]
  rfl

private theorem meta_view (src : Source) (n : full.Node) (out : full.Table) (id : NodeId)
    (k : token.TokenKind) (r : Row) :
    (metaRow src n id k r).view out =
      let here := decide (specTokenKind k = .kwImport) &&
        decide ((r.view out).tag = .metaName)
      let deferred := decide ((r.view out).tag = .deferName)
      let own := fun mode => (localHint src mode n.span.stop.val (specTokenKind k) deferred).view
      let root : ReadFlow := ⟨if here then some (resolve out id) else none,
        false, own .ts, own .tsx⟩
      (⟨root.join (r.view out).child, .empty, .plain,
        n.context.await_context, true, true, false⟩ : ReadRow) := by
  simp only [metaRow, view_row, view_join, view_child]
  by_cases kw : specTokenKind k = .kwImport
  · rw [kw]
    cases r with | mk _ _ label _ _ _ _ => cases label <;> rfl
  · simp [kw, Flow.view, localHint]

private theorem deferred_view (src : Source) (mode : Mode) (stop : Nat) (deferred : Bool) :
    (localHint src mode stop .kwImport deferred).view =
      if deferred then { dynamic := Full.deferCall src mode stop } else { importMeta := true } := by
  cases deferred <;> rfl

theorem inspect_unusual {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v) (self : resolve out id = some v)
    (group : family n.kind = .unusual) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, module_alias, get_eq, at_child, meta_property_eq,
        ordinary_eq, blocked_eq, Std.bind_ok, WP.spec_ok]
    case LoopDeclarations =>
      obtain ⟨n, sn, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, shape, rfl⟩ := Option.map_eq_some_iff.mp rest
      rw [h _ _ sn, loop_reuse shape]
    case TypeOfImport =>
      obtain ⟨n, sn, rest⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨_, shape, rfl⟩ := Option.map_eq_some_iff.mp rest
      rw [view_row, view_freeze, h.child sn, import_type_reuse shape]
      rfl
    case PrefixUnaryExpression | PostfixUnaryExpression =>
      obtain ⟨n, sn, rest⟩ := Option.bind_eq_some_iff.mp hd
      first | unfold decodeUnary at rest | unfold decodePostfix at rest
      split at rest
      · cases rest
        rw [view_row, h.child sn]
        erw [inspect_mk]
        simp [Full.Fields.childRoles, fields_cons, fields_nil,
          Full.FileSignal.Flow.join_empty]
        rfl
      · contradiction
    case ImportEqualsDeclaration =>
      obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ra
      rw [view_alias, h.child ha, h _ _ hb, as_external]
      erw [inspect_mk]
      simp [Full.Fields.childRoles, fields_cons, fields_nil,
        Full.FileSignal.Flow.join_empty]
      rfl
    case MetaProperty =>
      obtain ⟨n, sn, rest⟩ := Option.bind_eq_some_iff.mp hd
      rw [meta_view, h _ _ sn, as_meta, as_defer, self]
      unfold decodeMeta at rest
      split at rest
      next hnew =>
        cases rest
        erw [inspect_mk]
        simp [hnew, Full.Fields.childRoles, fields_cons, fields_nil,
          Full.FileSignal.Flow.join_empty]
        rfl
      next =>
        split at rest
        next himp =>
          cases rest
          erw [inspect_mk]
          simp only [himp, Full.Fields.childRoles, fields_cons, fields_nil,
            Full.FileSignal.Flow.join_empty, deferred_view, assemble, Full.Node.isImportMeta,
            Full.Node.importHints, Full.Node.identifierIs]
          rfl
        next => contradiction
  next => contradiction

end seedbed_typescript.parser.full.file_module
