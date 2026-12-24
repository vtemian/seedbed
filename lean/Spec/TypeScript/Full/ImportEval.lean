import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {node : Node} {tr : Derivation}

def Node.importParts : Node → Option (Option Node × Node × Option Node)
  | .mk _ .importDeclaration fields _ =>
    let .optionalMany _ (.optional clause (.child source (.derived (.optional attrs .nil)))) := fields
    some (clause, source, attrs)
  | _ => none

theorem staticImportKeyword_hit {r : Rule} {kw : Token} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (staticImportKeyword (r := r)) = .hit kw stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwImport ∧
      stop = kw.span.stop ∧ tr = { tokens := [kw] } := by
  obtain ⟨⟨_, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hk, hg, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, kind, _, rfl, rfl⟩ := typeKeyword_hit strict hk
  cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
  | error => simp [Doc.eval, hn] at hg
  | ok next =>
    rw [Doc.peek_guard _ hn] at hg
    split at hg
    · cases hg
      exact ⟨hs, kind, rfl, rfl⟩
    · contradiction

theorem importPart_hit {label : Alternative .import_declaration}
    {head : Body .import_declaration (Option Node × Node)} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (importPart label head) = .hit node stop tr) :
    ∃ kw clause source attrs q p term first middle last,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwImport ∧
      Doc.eval src.entry src.bytes call ctx kw.span.stop head = .hit (clause, source) q first ∧
      Doc.eval src.entry src.bytes call ctx q (opt (r := .import_declaration) (attachedAttributes true)) = .hit attrs p middle ∧
      call .terminator ctx p = .hit term stop last ∧
      node.span = ⟨kw.span.start, stop⟩ ∧ node.importParts = some (clause, source, attrs) ∧
      node.children = clause.toList ++ (source :: attrs.toList) ∧
      tr = ⟨kw :: (first.tokens ++ middle.tokens ++ last.tokens),
        ⟨.import_declaration, label.val, pos, stop⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨kw, ⟨clause, source⟩, attrs, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, kind, rfl, rfl⟩ := staticImportKeyword_hit strict hk
  obtain ⟨q, first, _, hh, hr, rfl⟩ := Doc.eval_seq_hit.mp ht
  obtain ⟨p, middle, last, ha, he, rfl⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit strict he
  exact ⟨kw, clause, source, attrs, q, p, term, first, middle, last, hs, kind, hh, ha, ending,
    rfl, rfl, by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

theorem importEqualsPart_hit {label : Alternative .import_equals_declaration} {typed : Bool}
    (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (importEqualsPart label typed) = .hit node stop tr) :
    ∃ kw name eq target q p s term phase first middle last,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwImport ∧
      Doc.eval src.entry src.bytes call ctx kw.span.stop (importPhase (r := .import_equals_declaration)
        (if typed then .typeOnly else .ordinary)) = .hit () q phase ∧
      call .identifier_reference ctx q = .hit name p first ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .ok eq ∧ eq.kind = .equal ∧
      call .module_reference ctx eq.span.stop = .hit target s middle ∧
      call .terminator ctx s = .hit term stop last ∧
      node = Node.inContext ctx ⟨kw.span.start, stop⟩ .importEqualsDeclaration
        (.optionalMany none (.child name (.flag typed (.child target .nil)))) ∧
      node.children = [name, target] ∧
      tr.marks = ⟨.import_equals_declaration, label.val, pos, stop⟩ ::
        (phase.marks ++ first.marks ++ middle.marks ++ last.marks) := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨kw, ⟨⟩, _, eq, target, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, kind, rfl, rfl⟩ := staticImportKeyword_hit strict hk
  obtain ⟨q, phase, _, hphase, hn, rfl⟩ := Doc.eval_seq_hit.mp ht
  obtain ⟨after, _, _, hi, hr, rfl⟩ := Doc.eval_seq_hit.mp hn
  obtain ⟨⟨_, ⟨⟩⟩, pair, rfl⟩ := Doc.eval_map_hit.mp hi
  obtain ⟨p, first, extra, binding, guardHit, rfl⟩ := Doc.eval_seq_hit.mp pair
  obtain ⟨rfl, rfl⟩ : after = p ∧ extra = {} := by
    rw [Doc.eval_negative] at guardHit
    simp only [negativeReply] at guardHit
    split at guardHit <;> grind
  obtain ⟨_, _, _, he, hb, rfl⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨equal, token, rfl, rfl⟩ := requiredRight_hit he
  obtain ⟨s, middle, last, reference, hend, rfl⟩ := Doc.eval_seq_hit.mp hb
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit strict hend
  exact ⟨kw, _, eq, target, q, _, s, term, phase, first, middle, last,
    hs, kind, hphase, binding, equal, token, reference, ending, rfl, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
