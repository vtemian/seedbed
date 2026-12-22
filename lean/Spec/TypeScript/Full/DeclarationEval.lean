import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t next : Token}

theorem declarationStart_named {r} (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwType ∨ t.kind = .kwInterface)
    (hn : scan src t.span.stop .normal ctx.mode = .ok next) :
    eval (owner := r) src call ctx pos declarationStart =
      if typeParameterName ctx next && !next.precedingLineBreak then .hit () pos {} else .fail .miss := by
  have hp : NameRole.property.accepts t.kind = true := by
    rcases hk with h | h <;> rw [h] <;> decide +kernel
  have skip : eval (owner := r) src call ctx pos declarationPrefix = .fail .miss := by
    have step : declarationPrefixStep t next = false := by
      rcases hk with h | h <;> simp [declarationPrefixStep, h]
    simp [declarationPrefix, eval, hs, hp, NameRole.accepts_ne_eof hp, jsxEscape, hn, step]
  have front : eval (owner := r) src call ctx pos (.many declarationPrefix) = .hit [] pos {} := by
    rw [eval_many, gather, skip]
  have first : eval src call ctx pos (tok (r := r) .at) = .fail .miss := by
    rcases hk with h | h <;> simp [tok, eval, hs, h]
  rw [declarationStart, eval_look, eval_choice, first, eval_map, eval_seq, front]
  by_cases name : NameRole.ordinary.accepts next.kind = true
  · rcases hk with h | h <;> cases allowed : ctx.permitsReference next.kind <;>
      cases line : next.precedingLineBreak <;>
      simp [declarationLead, referenceToken, eval, tok, hs, h, hn, name, NameRole.accepts_ne_eof name,
        jsxEscape, allowed, line, typeParameterName, choiceReply, bindReply, lookReply, Failure.speculate]
  · rcases hk with h | h <;>
      simp [declarationLead, referenceToken, eval, tok, hs, h, hn, name, typeParameterName,
        choiceReply, bindReply, lookReply, Failure.speculate]

theorem declaration_miss (no : eval (owner := .declaration) src call ctx pos declarationStart = .fail .miss) :
    eval src call ctx pos declaration = .fail .miss := by
  rw [declaration, eval_tag, ite_eq_left (by rfl), eval_map, eval_seq, no]
  rfl

theorem declaration_rollback (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwType ∨ t.kind = .kwInterface)
    (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (skip : typeParameterName ctx next = false ∨ next.precedingLineBreak = true) :
    eval src (run grammar src (d + 1)) ctx pos (opt (r := .statement) (.ref .declaration)) =
      .hit none pos {} := by
  rw [eval_opt, eval_ref]
  change optReply pos (eval src (run grammar src d) ctx pos declaration) = _
  rw [declaration_miss]
  · rfl
  · rw [declarationStart_named hs hk hn]
    rcases skip with h | h <;> simp [h]

theorem ambientModifier_flags (n : Node) :
    (ambientModifier n).flags = { n.flags with ambient := true } := by
  cases n
  rfl

theorem ambientModifier_children (n : Node) :
    (ambientModifier n).children = n.children := by
  cases n
  rfl

end Spec.TypeScript.Full
