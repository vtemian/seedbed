import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.Traversal
import Spec.TypeScript.Full.UpdateEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t : Token} {tr : Derivation} {build : Node → Node}

theorem Assertion.build_children (a : Assertion) (left ty : Node) :
    (a.build ctx left ty).children = [left, ty] ∧
      (a.build ctx left ty).span = ⟨left.span.start, ty.span.stop⟩ := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem Assertion.tail_hit {src : Read.Input} (a : Assertion) :
    Doc.eval src.entry src.bytes call ctx pos a.tail = .hit build stop tr ↔
      ∃ t ty inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = a.token ∧
        t.precedingLineBreak = false ∧ (t.flags.fixed || t.flags.braced) = false ∧
        call .type ctx t.span.stop = .hit ty stop inner ∧
        build = (fun left => a.build ctx left ty) ∧
        tr = ⟨t :: inner.tokens, ⟨.relational, a.label.val, pos, stop⟩ :: inner.marks⟩ := by
  constructor
  · intro hit
    obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨t, ty⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp h
    obtain ⟨_, _, inner, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨hw, he⟩ := Doc.eval_validate_hit.mp ht
    obtain ⟨hs, hk, _, hb, rfl, rfl⟩ := postfixToken_hit.mp hw
    exact ⟨t, ty, inner, hs, hk, hb, by simpa using he, Doc.eval_cut_hit.mp hc, rfl, rfl⟩
  · rintro ⟨t, ty, inner, hs, hk, hb, he, hc, rfl, rfl⟩
    refine Doc.eval_tag_hit.mpr ⟨by cases a <;> rfl, Derivation.append { tokens := [t] } inner,
      Doc.eval_mapWithContext_hit.mpr ⟨(t, ty), Doc.eval_seq_hit.mpr ⟨t.span.stop, { tokens := [t] },
        inner, ?_, Doc.eval_cut_hit.mpr hc, rfl⟩, rfl⟩, rfl⟩
    exact Doc.eval_validate_hit.mpr ⟨postfixToken_hit.mpr
      ⟨hs, hk, by rw [hk]; cases a <;> decide, hb, rfl, rfl⟩, by simp only [he]; rfl⟩

theorem assertionSuffix_lineBreak {src : Read.Input} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hb : t.precedingLineBreak = true) :
    Doc.eval src.entry src.bytes call ctx pos assertionSuffix = .fail .miss := by
  simp only [assertionSuffix, Assertion.tail, Doc.eval_mapWithContext,
    postfixToken_lineBreak _ hs hb, Doc.eval]
  rfl

theorem assertionSuffix_escape (a : Assertion) (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = a.token) (hb : t.precedingLineBreak = false)
    (he : (t.flags.fixed || t.flags.braced) = true) :
    eval src call ctx pos assertionSuffix = .fail (.syntaxError t.span.start) := by
  have active (a : Assertion) : enabled .relational a.label ctx = true := by cases a <;> rfl
  simp at he
  cases a <;> simp [assertionSuffix, Assertion.tail, active, eval_mapWithContext, eval, postfixToken,
    tok, hs, hk, Assertion.token, hb, he]

theorem assertionSuffix_hit (hit : eval src call ctx pos assertionSuffix = .hit build stop tr) :
    ∃ a : Assertion, ∃ mk q first ops rest,
      eval src call ctx pos a.tail = .hit mk q first ∧
      Repeated (fun p => eval src call ctx p afterType) q ops stop rest ∧
      build = (fun left => ops.foldl (fun x f => f x) (mk left)) ∧ tr = first.append rest := by
  obtain ⟨⟨mk, ops⟩, hp, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨q, first, rest, ha, ht, rfl⟩ := eval_seq_hit.mp hp
  rw [eval] at ha
  split at ha
  · exact ⟨.satisfies, mk, q, first, ops, rest, ha, (eval_many_hit.mp ht).2, rfl, rfl⟩
  · exact ⟨.asType, mk, q, first, ops, rest, ha, (eval_many_hit.mp ht).2, rfl, rfl⟩

end Spec.TypeScript.Full
