import Proofs.TypeScript.Parser.FullSignalFamily
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

private theorem primitive_leaf (src : Source) (span : Span) (flags : Full.Flags) (k : token.TokenKind)
    {v : Full.Node} (hd : Full.keywordNode (Full.primitiveSelect (specTokenKind k)) span flags = some v) :
    Full.FileSignal.inspect src v = ⟨.empty, .empty, .plain, flags.awaitContext, true, true, false⟩ := by
  cases hs : Full.primitiveSelect (specTokenKind k) with
  | none => rw [hs] at hd; contradiction
  | some x =>
    rw [hs] at hd
    have hm := (Full.primitiveSelect_some.mp hs).1
    simp only [Full.primitiveKeywords, Full.dottedKeywords, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hd <;> erw [inspect_mk] <;> rfl

private theorem token_tag (k : token.TokenKind) :
    tokenTag k =
      match specTokenKind k with
      | .kwExport => .ExportWord
      | .kwDeclare => .DeclareWord
      | _ => .Plain := by
  cases k <;> rfl

private theorem modifier_leaf (src : Source) (span : Span) (flags : Full.Flags) (k : token.TokenKind)
    {v : Full.Node} (hd : Full.keywordNode (Full.modifierSelect (specTokenKind k)) span flags = some v) :
    Full.FileSignal.inspect src v =
      ⟨.empty, .empty, (tokenTag k).view, flags.awaitContext, true, true, false⟩ := by
  cases hs : Full.modifierSelect (specTokenKind k) with
  | none => rw [hs] at hd; contradiction
  | some x =>
    rw [hs] at hd
    obtain ⟨hm, hk⟩ := Full.modifierSelect_some.mp hs
    rw [token_tag, hk]
    simp only [Full.modifierKeywords, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> cases hd <;> erw [inspect_mk] <;> rfl

theorem inspect_leaf {src : Slice U8} {t : Table} {out table : full.Table} {id : NodeId}
    {n : full.Node} {v : Full.Node} (_h : Valid (specSource src) out t table)
    (hd : decodeNode (specSource src) table n = some v)
    (group : family n.kind = .leaf) :
    inspect src t id n ⦃ r => r.view out = Full.FileSignal.inspect (specSource src) v ⦄ := by
  obtain ⟨span, ctx, kind⟩ := n
  unfold decodeNode at hd
  split at hd
  next =>
    cases kind <;> try contradiction
    all_goals
      simp only [inspect, identifier_eq, token_eq, imported_eq, empty_eq, ordinary_eq, blocked_eq, Std.bind_ok,
        WP.spec_ok]
    case Identifier =>
      cases hd
      erw [inspect_mk]
      simp only [identityRow, view_row, specSpan]
      simp only [tag, assemble, Full.Node.identifierIs, Full.Node.span, Full.Node.kind]
      simp only [Full.Fields.childRoles, fields_nil, Full.FileSignal.Flow.empty, Bool.and_false,
        Bool.or_false]
      by_cases thisWord : (replayName (specSource src) span.start.val span.stop.val ==
          some (Initial.ascii "this")) = true
      · simp only [thisWord, ↓reduceIte]
        rfl
      · by_cases metaWord : (replayName (specSource src) span.start.val span.stop.val ==
            some (Initial.ascii "meta")) = true
        · simp only [thisWord, metaWord, ↓reduceIte]
          rfl
        · by_cases deferred : (replayName (specSource src) span.start.val span.stop.val ==
              some (Initial.ascii "defer")) = true <;>
            simp only [thisWord, metaWord, deferred, ↓reduceIte] <;> rfl
    case KeywordType =>
      erw [primitive_leaf _ _ _ _ hd]
      rfl
    case Modifier =>
      erw [modifier_leaf _ _ _ _ hd]
      rfl
    case Operator =>
      obtain ⟨op, _, rfl⟩ := Option.map_eq_some_iff.mp hd
      cases op <;> erw [inspect_mk] <;> rfl
    case MissingTypeReference | JsDocFunctionReference =>
      cases hd
      erw [inspect_mk]
      simp (disch := rfl) [Full.Fields.childRoles, fields_cons, fields_nil,
        Full.FileSignal.Flow.join_empty, Full.FileSignal.select,
        usage, Full.FileSignal.assemble]
      erw [inspect_mk]
      rfl
    all_goals
      cases hd
      erw [inspect_mk]
      rfl
  next => contradiction

end seedbed_typescript.parser.full.file_module
