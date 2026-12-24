import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {t next : Token}

theorem variableLead_named {r} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .kwType ∨ t.kind = .kwInterface) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos variableLead = .fail .miss := by
  rcases hk with h | h <;>
    simp [variableLead, letLead, constLead, awaitUsingLead, resourceLead, Doc.eval, tok, hs, h]

theorem declarationStart_named {r} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .kwType ∨ t.kind = .kwInterface)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationStart =
      if typeParameterName ctx next && !next.precedingLineBreak then .hit () pos {} else .fail .miss := by
  have hp : NameRole.property.accepts t.kind = true := by
    rcases hk with h | h <;> rw [h] <;> decide +kernel
  have skip : Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationPrefix = .fail .miss := by
    have step : declarationPrefixStep t next = false := by
      rcases hk with h | h <;> simp [declarationPrefixStep, h]
    simp [declarationPrefix, Doc.eval, hs, hp, NameRole.accepts_ne_eof hp, jsxEscape, hn, step]
  have front : Doc.eval (owner := r) src.entry src.bytes call ctx pos (.many declarationPrefix) = .hit [] pos {} := by
    rw [Doc.eval_many, gather, skip]
  have first : Doc.eval src.entry src.bytes call ctx pos (tok (r := r) .at) = .fail .miss := by
    rcases hk with h | h <;> simp [tok, Doc.eval, hs, h]
  have vars := variableLead_named (r := r) (call := call) (ctx := ctx) hs hk
  rw [declarationStart, Doc.eval_look, Doc.eval_choice, first, Doc.eval_map, Doc.eval_seq, front]
  by_cases name : NameRole.ordinary.accepts next.kind = true
  · rcases hk with h | h <;> cases allowed : ctx.permitsReference next.kind <;>
      cases line : next.precedingLineBreak <;>
      simp [declarationLead, vars, referenceToken, Doc.eval, tok, hs, h, hn, name, NameRole.accepts_ne_eof name,
        jsxEscape, allowed, line, typeParameterName, choiceReply, bindReply, lookReply, Failure.speculate]
  · rcases hk with h | h <;>
      simp [declarationLead, vars, referenceToken, Doc.eval, tok, hs, h, hn, name, typeParameterName,
        choiceReply, bindReply, lookReply, Failure.speculate]

theorem declaration_miss (no : Doc.eval (owner := .declaration) src.entry src.bytes call ctx pos declarationStart = .fail .miss) :
    Doc.eval src.entry src.bytes call ctx pos declaration = .fail .miss := by
  rw [declaration, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_map, Doc.eval_seq, no]
  rfl

theorem declaration_rollback (d : Nat) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = .kwType ∨ t.kind = .kwInterface)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next)
    (skip : typeParameterName ctx next = false ∨ next.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos (opt (r := .statement) (.ref .declaration)) =
      .hit none pos {} := by
  rw [Doc.eval_opt, Doc.eval_ref]
  change optReply pos (Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos declaration) = _
  rw [declaration_miss]
  · rfl
  · rw [declarationStart_named hs hk hn]
    rcases skip with h | h <;> simp [h]

theorem declarationModifiers_variable_export (ms : Items Node) (span : Span) (decls : Node)
    (flags : Flags) {isDefault : Bool} (exported : exportModifier ms = some isDefault) :
    let n := declarationModifiers ms
      (.mk span .variableStatement (.optionalMany none (.child decls .nil)) flags)
    n.children = ms.values ++ [decls] ∧ ∃ m ∈ n.children, m.kind = .exportKeyword := by
  have present : (ms.values.any (fun m => m.kind == .exportKeyword)) = true := by
    unfold exportModifier at exported
    split at exported
    · assumption
    · contradiction
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp present
  dsimp only
  refine ⟨?_, m, ?_, beq_iff_eq.mp he⟩
  · simp [declarationModifiers, Node.children, Fields.children]
  · simp [declarationModifiers, Node.children, Fields.children, hm]

theorem ambientModifier_flags (n : Node) :
    (ambientModifier n).flags = { n.flags with ambient := true } := by
  cases n
  rfl

theorem ambientModifier_children (n : Node) :
    (ambientModifier n).children = n.children := by
  cases n
  rfl

end Spec.TypeScript.Full
