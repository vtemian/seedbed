import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {node : Node} {tr : Derivation}

def Node.importParts : Node → Option (Option Node × Node × Option Node)
  | .mk _ .importDeclaration fields _ =>
    let .optionalMany _ (.optional clause (.child source (.derived (.optional attrs .nil)))) := fields
    some (clause, source, attrs)
  | _ => none

theorem staticImportKeyword_hit {r : Rule} {kw : Token} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (staticImportKeyword (r := r)) = .hit kw stop tr) :
    scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = .kwImport ∧
      stop = kw.span.stop ∧ tr = { tokens := [kw] } := by
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hk, hg, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, kind, _, rfl, rfl⟩ := typeKeyword_hit strict hk
  cases hn : scan src t.span.stop .normal ctx.mode with
  | error => simp [eval, hn] at hg
  | ok next =>
    rw [peek_guard _ hn] at hg
    split at hg
    · cases hg
      exact ⟨hs, kind, rfl, rfl⟩
    · contradiction

theorem importPart_hit {label : Alternative .import_declaration}
    {head : Body .import_declaration (Option Node × Node)} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (importPart label head) = .hit node stop tr) :
    ∃ kw clause source attrs q p term first middle last,
      scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = .kwImport ∧
      eval src call ctx kw.span.stop head = .hit (clause, source) q first ∧
      eval src call ctx q (opt (r := .import_declaration) (attachedAttributes true)) = .hit attrs p middle ∧
      call .terminator ctx p = .hit term stop last ∧
      node.span = ⟨kw.span.start, stop⟩ ∧ node.importParts = some (clause, source, attrs) ∧
      node.children = clause.toList ++ (source :: attrs.toList) ∧
      tr = ⟨kw :: (first.tokens ++ middle.tokens ++ last.tokens),
        ⟨.import_declaration, label.val, pos, stop⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨kw, ⟨clause, source⟩, attrs, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, kind, rfl, rfl⟩ := staticImportKeyword_hit strict hk
  obtain ⟨q, first, _, hh, hr, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨p, middle, last, ha, he, rfl⟩ := eval_seq_hit.mp hr
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit strict he
  exact ⟨kw, clause, source, attrs, q, p, term, first, middle, last, hs, kind, hh, ha, ending,
    rfl, rfl, by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

theorem importEqualsPart_hit {label : Alternative .import_equals_declaration} {typed : Bool}
    (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (importEqualsPart label typed) = .hit node stop tr) :
    ∃ kw name eq target q p s term phase first middle last,
      scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = .kwImport ∧
      eval src call ctx kw.span.stop (importPhase (r := .import_equals_declaration)
        (if typed then .typeOnly else .ordinary)) = .hit () q phase ∧
      call .identifier_reference ctx q = .hit name p first ∧
      scan src p .normal ctx.mode = .ok eq ∧ eq.kind = .equal ∧
      call .module_reference ctx eq.span.stop = .hit target s middle ∧
      call .terminator ctx s = .hit term stop last ∧
      node = Node.inContext ctx ⟨kw.span.start, stop⟩ .importEqualsDeclaration
        (.optionalMany none (.child name (.flag typed (.child target .nil)))) ∧
      node.children = [name, target] ∧
      tr.marks = ⟨.import_equals_declaration, label.val, pos, stop⟩ ::
        (phase.marks ++ first.marks ++ middle.marks ++ last.marks) := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨kw, ⟨⟩, _, eq, target, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, kind, rfl, rfl⟩ := staticImportKeyword_hit strict hk
  obtain ⟨q, phase, _, hphase, hn, rfl⟩ := eval_seq_hit.mp ht
  obtain ⟨after, _, _, hi, hr, rfl⟩ := eval_seq_hit.mp hn
  obtain ⟨⟨name, ⟨⟩⟩, pair, rfl⟩ := eval_map_hit.mp hi
  obtain ⟨p, first, extra, binding, guardHit, rfl⟩ := eval_seq_hit.mp pair
  obtain ⟨rfl, rfl⟩ : after = p ∧ extra = {} := by
    rw [eval_negative] at guardHit
    simp only [negativeReply] at guardHit
    split at guardHit <;> grind
  obtain ⟨_, _, _, he, hb, rfl⟩ := eval_seq_hit.mp hr
  obtain ⟨equal, token, rfl, rfl⟩ := requiredRight_hit he
  obtain ⟨s, middle, last, reference, hend, rfl⟩ := eval_seq_hit.mp hb
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit strict hend
  exact ⟨kw, name, eq, target, q, _, s, term, phase, first, middle, last,
    hs, kind, hphase, binding, equal, token, reference, ending, rfl, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
