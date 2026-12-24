import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.EvalStringAhead
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.Rules.ClassConstructor

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

private theorem guardedName_hit {α} {a : Body .constructor_declaration α}
    {test : Context → α → Bool} {x : α}
    (hit : Doc.eval src.entry src.bytes call ctx pos (.guard test a) = .hit x stop tr) :
    Doc.eval src.entry src.bytes call ctx pos a = .hit x stop tr ∧ test ctx x = true := by
  rw [Doc.eval] at hit
  split at hit
  · contradiction
  next y q first parsed =>
    split at hit
    next ok => cases hit; exact ⟨parsed, ok⟩
    · contradiction

private theorem scannedUnits {units : List Nat}
    (hit : Doc.eval (owner := .constructor_declaration) src.entry src.bytes call ctx pos
      .stringAhead = .hit units stop tr) :
    stringAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) = some units ∧
      stop = pos ∧ tr = {} := by
  rw [Doc.eval] at hit
  cases hs : stringAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) with
  | none => rw [hs] at hit; contradiction
  | some => rw [hs] at hit; cases hit; exact ⟨rfl, rfl, rfl⟩

theorem quotedConstructor_hit {name : Token}
    (hit : Doc.eval src.entry src.bytes call ctx pos quotedConstructor = .hit name stop tr) :
    stringAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) = some (ascii "constructor") ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok name ∧ name.kind = .stringLiteral ∧
      stop = name.span.stop ∧ tr = { tokens := [name] } ∧
      ∃ next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok next ∧ next.kind = .leftParen := by
  obtain ⟨⟨units, t, next⟩, hg, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨hp, valid⟩ := guardedName_hit (src := src) hg
  simp only [Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨_, _, _, ha, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨decoded, rfl, rfl⟩ := scannedUnits (src := src) ha
  obtain ⟨_, _, _, ht, hn, rfl⟩ := Doc.eval_seq_hit.mp hr
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit (src := src) ht
  obtain ⟨follow, rfl, rfl⟩ := Doc.peek_hit_iff.mp hn
  exact ⟨decoded.trans (congrArg some valid.1), hs, hk, rfl, rfl, next, follow, valid.2⟩

end Spec.TypeScript.Full
