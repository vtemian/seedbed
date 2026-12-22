import Spec.TypeScript.EvalStringAhead
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.Rules.ClassConstructor

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

private theorem guardedName_hit {α} {a : Body .constructor_declaration α}
    {test : Context → α → Bool} {x : α}
    (hit : eval src call ctx pos (.guard test a) = .hit x stop tr) :
    eval src call ctx pos a = .hit x stop tr ∧ test ctx x = true := by
  rw [eval] at hit
  split at hit
  · contradiction
  next y q first parsed =>
    split at hit
    next ok => cases hit; exact ⟨parsed, ok⟩
    · contradiction

theorem quotedConstructor_hit {name : Token}
    (hit : eval src call ctx pos quotedConstructor = .hit name stop tr) :
    stringAhead src pos = some (ascii "constructor") ∧
      scan src pos .normal ctx.mode = .ok name ∧ name.kind = .stringLiteral ∧
      stop = name.span.stop ∧ tr = { tokens := [name] } ∧
      ∃ next, scan src stop .normal ctx.mode = .ok next ∧ next.kind = .leftParen := by
  obtain ⟨⟨units, t, next⟩, hg, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨hp, valid⟩ := guardedName_hit hg
  simp only [Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨_, _, _, ha, hr, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨decoded, rfl, rfl⟩ := stringAhead_hit.mp ha
  obtain ⟨_, _, _, ht, hn, rfl⟩ := eval_seq_hit.mp hr
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
  obtain ⟨follow, rfl, rfl⟩ := peek_hit_iff.mp hn
  exact ⟨decoded.trans (congrArg some valid.1), hs, hk, rfl, rfl, next, follow, valid.2⟩

end Spec.TypeScript.Full
