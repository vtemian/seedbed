import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Suffix

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {kw t : Token} {tr : Derivation}

theorem jsdocModule_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos jsdocModule = .hit kw stop tr) :
    scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = .kwModule ∧ kw.flags = .plain ∧
      stop = pos ∧ tr = {} := by
  obtain ⟨hg, hv⟩ := eval_validate_hit.mp hit
  rw [eval] at hg
  split at hg
  · contradiction
  next u _ _ hu =>
    split at hg
    next hk =>
      cases hg
      obtain ⟨hs, rfl, rfl⟩ := peek_hit_iff.mp hu
      refine ⟨hs, by simpa using hk, ?_, rfl, rfl⟩
      cases he : u.flags with
      | mk fixed braced =>
        cases fixed <;> cases braced <;> simp [he, strict] at hv <;> rfl
    · contradiction

theorem jsdocPathBoundary_result :
    eval src call ctx pos jsdocPathBoundary =
      match scan src pos .normal ctx.mode with
      | .error _ => .fail (.syntaxError pos)
      | .ok next => if next.leading = [] then .hit () pos {} else .fail (.syntaxError pos) := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [jsdocPathBoundary, eval, hs, Failure.speculate]
  | ok next =>
    cases hl : next.leading <;> simp [jsdocPathBoundary, eval, hs, hl, Failure.speculate]

private theorem jsdocPathSuffix_hit {tail : Option Unit}
    {head : Body .jsdoc_namepath_type (Token × Token)}
    (hit : eval src call ctx pos (.suffix (fun _ (k, v) => k.span.stop < v.span.stop)
      head jsdocPathBoundary) = .hit ((kw, t), tail) stop tr) :
    eval src call ctx pos head = .hit (kw, t) stop tr ∧
      (kw.span.stop < t.span.stop → ∃ next, scan src stop .normal ctx.mode = .ok next ∧
        next.leading = []) := by
  cases tail with
  | none =>
    obtain ⟨hh, skip⟩ := eval_suffix_none.mp hit
    refine ⟨hh, fun extended => ?_⟩
    rcases skip with hs | hm
    · simp [extended] at hs
    · rw [jsdocPathBoundary_result] at hm
      split at hm
      · contradiction
      · split at hm <;> contradiction
  | some unit =>
    obtain ⟨q, first, _, hh, _, hb, rfl⟩ := eval_suffix_some.mp hit
    rw [jsdocPathBoundary_result] at hb
    split at hb
    · contradiction
    next next hs =>
      split at hb
      next hl =>
        cases hb
        exact ⟨by simpa [Derivation.append] using hh, fun _ => ⟨next, hs, hl⟩⟩
      · contradiction

theorem jsdocNamepathType_hit {value : Node} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos jsdocNamepathType = .hit value stop tr) :
    ∃ kw t, scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = .kwModule ∧ kw.flags = .plain ∧
      scan src pos .jsdocNamepath ctx.mode = .ok t ∧ t.kind = .jsdocNamepath ∧
      t.goal = .jsdocNamepath ∧ stop = t.span.stop ∧
      (kw.span.stop < stop → ∃ next, scan src stop .normal ctx.mode = .ok next ∧ next.leading = []) ∧
      value = Node.inContext ctx t.span .jSDocNamepathType (.derived .nil) ∧ value.children = [] ∧
      tr = ⟨[t], [⟨.jsdoc_namepath_type, "module", pos, stop⟩]⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨⟨kw, t⟩, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨hh, boundary⟩ := jsdocPathSuffix_hit hp
  obtain ⟨_, _, _, hk, ht, rfl⟩ := eval_seq_hit.mp hh
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := jsdocModule_hit strict hk
  rw [eval] at ht
  split at ht
  · contradiction
  next path hp =>
    split at ht
    next h =>
      cases ht
      exact ⟨kw, path, hs, kind, plain, hp, h.1, (scan_valid hp).2.1, rfl, boundary, rfl, rfl, rfl⟩
    · contradiction

end Spec.TypeScript.Full
