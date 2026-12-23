import Spec.TypeScript.Full.AssignmentOperator
import Spec.TypeScript.Full.KeywordTypeEval
import Spec.TypeScript.Full.TypeGroupEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

def primitiveSelect (k : TokenKind) : Option (Leaf .keyword_type) :=
  primitiveKeywords.find? (fun x => k == x.token)

theorem primitiveSelect_some {k : TokenKind} {x : Leaf .keyword_type} :
    primitiveSelect k = some x ↔ x ∈ primitiveKeywords ∧ k = x.token :=
  findToken_some primitiveKeywords_distinct

private def primitiveFields : (layout : List Slot) → Option (Fields Node layout)
  | [] => some .nil
  | _ :: _ => none

def primitiveNode (k : TokenKind) (span : Span) (flags : Flags) : Option Node :=
  (primitiveSelect k).bind fun x =>
    (primitiveFields x.kind.layout).map fun fs => .mk span x.kind fs flags

theorem primitiveNode_span {k : TokenKind} {span : Span} {flags : Flags} {n : Node}
    (h : primitiveNode k span flags = some n) : n.span = span := by
  unfold primitiveNode at h
  obtain ⟨_, _, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  rfl

theorem primitiveSelect_node {k : TokenKind} {x : Leaf .keyword_type}
    (hs : primitiveSelect k = some x) (t : Token) (flags : Flags) :
    primitiveNode k t.span flags = some (.mk t.span x.kind (x.fields t) flags) := by
  rw [primitiveNode, hs]
  have hm := (primitiveSelect_some.mp hs).1
  simp only [primitiveKeywords, dottedKeywords, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem run_keyword_type_select (d : Nat) :
    run grammar src (d + 1) .keyword_type ctx pos =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        match primitiveSelect t.kind with
        | none => .fail .miss
        | some x => x.keywordReply src ctx pos t (t.kind != .kwVoid) :=
  run_keyword_type d

def thisTypeReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwThis then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else .hit (Node.inContext ctx t.span .thisType .nil) t.span.stop
        ⟨[t], [⟨.this_type, "this", pos, t.span.stop⟩]⟩
    else .fail .miss

theorem run_this_type (d : Nat) :
    run grammar src (d + 1) .this_type ctx pos = thisTypeReply src ctx pos := by
  change eval src (run grammar src d) ctx pos thisType = _
  rw [thisType_result, thisTypeReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => by_cases hk : t.kind = .kwThis <;> simp [hk]

theorem eval_typeKeyword {r : Rule} (k : TokenKind) (hn : k ≠ .eof) :
    eval src call ctx pos (typeKeyword (r := r) k) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = k then
          if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
            .fail (.syntaxError t.span.start)
          else .hit t t.span.stop { tokens := [t] }
        else .fail .miss := by
  rw [typeKeyword, eval, tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = k
    · have he : t.kind ≠ .eof := fun h => hn (hk.symm.trans h)
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;> rfl
    · simp [hk]

def asyncArrowHeadReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwAsync then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else
        match scan src t.span.stop .normal ctx.mode with
        | .error e => .fail (.lexical e)
        | .ok next =>
          if next.precedingLineBreak then .fail .miss
          else .hit (Node.inContext ctx t.span .asyncKeyword .nil) t.span.stop
            ⟨[t], [⟨.async_arrow_head, "async", pos, t.span.stop⟩]⟩
    else .fail .miss

theorem run_async_arrow_head (d : Nat) :
    run grammar src (d + 1) .async_arrow_head ctx pos = asyncArrowHeadReply src ctx pos := by
  change eval src (run grammar src d) ctx pos asyncArrowHead = _
  rw [asyncArrowHead, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval,
    eval_typeKeyword .kwAsync (by decide), asyncArrowHeadReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwAsync
    · simp only [ite_eq_left hk]
      by_cases he : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) = true
      · simp only [ite_eq_left he, markReply]
      · simp only [ite_eq_right he, eval]
        cases scan src t.span.stop .normal ctx.mode with
        | error => rfl
        | ok next =>
          dsimp only
          by_cases hl : next.precedingLineBreak = true <;> simp [hl, markReply, Derivation.append]
    · simp [hk, markReply]

end Spec.TypeScript.Full
