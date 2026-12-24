import Spec.TypeScript.Cost
import Spec.TypeScript.Full.Rules.TypeProbe
import Spec.TypeScript.Hits
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos start stop : Nat}

theorem typeArgumentsInExpression_replay {r : Rule} {α : Type}
    (miss : call .type_arguments_in_expression ctx pos = .fail .miss)
    (fallback : Body r α) :
    eval src call ctx pos
        (.map Prod.snd (.seq (opt (.ref .type_arguments_in_expression)) fallback)) =
      eval src call ctx pos fallback := by
  rw [eval, eval, eval_opt, eval_ref, miss]
  simp only [optReply]
  cases eval src call ctx pos fallback <;> rfl

theorem typeArgumentsInExpression_angles {mode : Mode} {items : List Trivia} {b : Nat}
    {full short : TokenKind} (hp : pos ≤ src.length)
    (lead : leading src pos = .ok (items, start))
    (first : readByte src start = some ⟨b, start + 1⟩) (hb : b = 60 ∨ b = 62)
    (punct : punctuator src start mode = some (full, stop))
    (hs : splitPunctuator .typeDelimiter full = some short) :
    scan src pos .typeDelimiter mode =
      .ok ⟨short, ⟨start, start + 1⟩, items, .typeDelimiter, .plain⟩ ∧
    scan src pos .normal mode = .ok ⟨full, ⟨start, stop⟩, items, .normal, .plain⟩ := by
  rw [punctuator, first] at punct
  change punctuatorAfter src ⟨b, start + 1⟩ mode = _ at punct
  rcases hb with rfl | rfl <;>
    simp [scan, Nat.not_lt_of_le hp, scanLeading, lead, goalLexeme, lexeme, first, nameLead,
      nameStart, stringLead, templateLead, numberLead, digit, symbol, punct, contextualHit, hs,
      show splitPunctuator .normal full = none from rfl] <;> exact ⟨rfl, rfl⟩

theorem canFollowTypeArguments_requests (charge : Cost.Charge) :
    Cost.requests src call charge ctx pos canFollowTypeArguments ≤ 8 := by
  have bound := Cost.requests_bound (b := 1) (charge := fun _ _ _ => 0)
    (by decide) (fun _ _ _ => by decide) src call ctx pos canFollowTypeArguments
  exact bound

theorem typeArgumentsInExpression_requests (charge : Cost.Charge) :
    Cost.requests src call charge ctx pos typeArgumentsInExpression ≤
      Cost.requests src call charge ctx pos expressionTypeList + 8 := by
  rw [typeArgumentsInExpression, Cost.requests, Cost.requests, Cost.requests]
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  · exact canFollowTypeArguments_requests charge

end Spec.TypeScript.Full
