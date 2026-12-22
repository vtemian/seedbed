import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem annotation_hit (hit : eval src call ctx pos annotation = .hit value stop tr) :
    ∃ t inner, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .colon ∧
      call .type ctx t.span.stop = .hit value stop inner ∧
      tr = ⟨t :: inner.tokens, ⟨.annotation, "colon", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
  obtain ⟨_, _, inner, ht, hc, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
  exact ⟨t, inner, hs, hk, eval_cut_hit.mp hc, rfl⟩

theorem annotation_miss :
    eval src call ctx pos annotation = .fail .miss ↔
      ∃ t, scan src pos .normal ctx.mode = .ok t ∧ t.kind ≠ .colon := by
  rw [annotation, eval_tag, ite_eq_left (by rfl)]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, tok, hs, markReply]
  | ok t =>
    by_cases hk : t.kind = .colon
    · cases hc : call .type ctx t.span.stop with
      | fail reason => cases reason <;> simp [eval, tok, hs, hk, hc, markReply]
      | hit => simp [eval, tok, hs, hk, hc, markReply]
    · simp [eval, tok, hs, hk, markReply]

theorem Node.thisParameter_children (t : Token) (ty : Option Node) :
    (Node.thisParameter ctx t ty stop).children =
      Node.inContext ctx t.span .identifier (.derived .nil) :: ty.toList := by
  simp [Node.thisParameter, Node.inContext, Node.children, Fields.children]

theorem thisParameter_hit {d : Nat}
    (hit : run grammar src (d + 2) .this_parameter ctx pos = .hit value stop tr) :
    ∃ t next ty, scan src pos .normal ctx.mode = .ok t ∧ t.kind = .kwThis ∧
      scan src t.span.stop .normal ctx.mode = .ok next ∧
      value = Node.thisParameter ctx t ty stop ∧ value.flags = .ofContext ctx ∧
      value.children = Node.inContext ctx t.span .identifier (.derived .nil) :: ty.toList ∧
      match ty with
      | none => next.kind ≠ .colon ∧ stop = t.span.stop ∧
          tr = ⟨[t], [⟨.this_parameter, "this", pos, stop⟩]⟩
      | some target => next.kind = .colon ∧ ∃ inner,
          run grammar src d .type ctx next.span.stop = .hit target stop inner ∧
          tr = ⟨t :: next :: inner.tokens, ⟨.this_parameter, "this", pos, stop⟩ ::
            ⟨.annotation, "colon", t.span.stop, stop⟩ :: inner.marks⟩ := by
  change eval src (run grammar src (d + 1)) ctx pos thisParameter = _ at hit
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, ty, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ht, ha, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
  obtain ⟨_, _, _, ho, he, rfl⟩ := eval_seq_hit.mp ha
  rw [eval_here] at he
  cases he
  cases ty with
  | none =>
    obtain ⟨miss, rfl, rfl⟩ := eval_opt_none.mp ho
    change eval src (run grammar src d) ctx t.span.stop annotation = .fail .miss at miss
    obtain ⟨next, hn, ne⟩ := annotation_miss.mp miss
    exact ⟨t, next, none, hs, hk, hn, rfl, rfl, Node.thisParameter_children t none, ne, rfl, rfl⟩
  | some target =>
    have hc := eval_opt_some.mp ho
    change eval src (run grammar src d) ctx t.span.stop annotation = _ at hc
    obtain ⟨next, inner, hn, eq, body, rfl⟩ := annotation_hit hc
    exact ⟨t, next, some target, hs, hk, hn, rfl, rfl, Node.thisParameter_children t _,
      eq, inner, body, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
