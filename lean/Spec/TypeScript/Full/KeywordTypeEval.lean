import Spec.TypeScript.Full.LiteralEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

def Leaf.keywordReply {r} (leaf : Leaf r) (src : Source) (ctx : Context) (pos : Nat)
    (t : Token) (noDot : Bool) : Reply Node :=
  let matched := if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
      Reply.fail (.syntaxError t.span.start)
    else leaf.hit ctx pos t
  if noDot then
    match scan src t.span.stop .normal ctx.mode with
    | .error d => .fail (.lexical d)
    | .ok next => if next.kind = .dot then .fail .miss else matched
  else matched

theorem typeKeywordLeaf_result {r : Rule} {leaf : Leaf r} (noDot : Bool) (ha : leaf.active ctx)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (typeKeywordLeaf leaf noDot) =
      if t.kind = leaf.token then leaf.keywordReply src ctx pos t noDot else .fail .miss := by
  by_cases hk : t.kind = leaf.token
  · cases noDot
    · simp [typeKeywordLeaf, Leaf.keywordReply, Leaf.hit, Form.mapWithContext, eval, ha.1, ha.2,
        tok, hs, hk, Derivation.append]
      by_cases he : ctx.flags.typeProbe = false ∧ (t.flags.fixed = true ∨ t.flags.braced = true) <;>
        simp [he]
    · cases hn : scan src t.span.stop .normal ctx.mode with
      | error => simp [typeKeywordLeaf, Leaf.keywordReply, Form.mapWithContext, eval, ha.1, ha.2, tok, hs, hk, hn]
      | ok next =>
        by_cases hd : next.kind = .dot <;> simp [typeKeywordLeaf, Leaf.keywordReply, Leaf.hit,
          Form.mapWithContext, eval, ha.1, ha.2, tok, hs, hk, hn, hd, Derivation.append]
        by_cases he : ctx.flags.typeProbe = false ∧ (t.flags.fixed = true ∨ t.flags.braced = true) <;>
          simp [he]
  · cases noDot <;> simp [typeKeywordLeaf, Form.mapWithContext, eval, ha.1, tok, hs, hk]

def primitiveKeywords := dottedKeywords ++ [voidType]

theorem primitiveKeywords_distinct : (primitiveKeywords.map Leaf.token).Nodup := by decide +kernel

private theorem dottedKeywords_active (ctx : Context) : ∀ x ∈ dottedKeywords, x.active ctx := by
  simp only [dottedKeywords, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩

private theorem keywordChoices {xs : List (Leaf .keyword_type)}
    (ha : ∀ x ∈ xs, x.active ctx) (nd : ((xs ++ [voidType]).map Leaf.token).Nodup)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (xs.foldr (fun x rest => .choice (typeKeywordLeaf x true) rest)
      (typeKeywordLeaf voidType)) =
      match (xs ++ [voidType]).find? (fun x => t.kind == x.token) with
      | none => .fail .miss
      | some x => x.keywordReply src ctx pos t (t.kind != .kwVoid) := by
  induction xs with
  | nil =>
    rw [List.foldr_nil, typeKeywordLeaf_result _ ⟨rfl, by decide⟩ hs]
    by_cases h : t.kind = .kwVoid <;>
      simp [show voidType.token = .kwVoid from rfl, h]
  | cons x xs ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at nd
    have tail := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy)) nd.2
    rw [List.foldr_cons, eval_choice, typeKeywordLeaf_result _ (ha x (by simp)) hs,
      tail, List.cons_append, List.find?_cons]
    by_cases hk : t.kind = x.token
    · have hne : x.token ≠ .kwVoid :=
        fun e => nd.1 (List.mem_map.mpr ⟨voidType, by simp, e.symm⟩)
      have none : (xs ++ [voidType]).find? (fun y => t.kind == y.token) = Option.none := by
        apply List.find?_eq_none.mpr
        intro y hy he
        exact nd.1 (List.mem_map.mpr ⟨y, hy, (hk.symm.trans (eq_of_beq he)).symm⟩)
      rw [none]
      have hb : (x.token != .kwVoid) = true := by simpa using hne
      simp [hk, hb]
      cases x.keywordReply src ctx pos t true with
      | hit => rfl
      | fail reason => cases reason <;> rfl
    · have hne : (t.kind == x.token) = false := by simp [hk]
      rw [ite_eq_right hk, hne]
      rfl

def keywordTypeReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error d => .fail (.lexical d)
  | .ok t =>
    match primitiveKeywords.find? (fun x => t.kind == x.token) with
    | none => .fail .miss
    | some x => x.keywordReply src ctx pos t (t.kind != .kwVoid)

theorem run_keyword_type (d : Nat) :
    run grammar src (d + 1) .keyword_type ctx pos = keywordTypeReply src ctx pos := by
  change eval src (run grammar src d) ctx pos keywordType = _
  unfold keywordTypeReply
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    simp only [keywordType, dottedKeywords, List.foldr_cons, typeKeywordLeaf, eval,
      Form.mapWithContext, tok, ite_true, hs]
    rfl
  | ok t =>
    exact keywordChoices (call := run grammar src d) (dottedKeywords_active ctx)
      primitiveKeywords_distinct hs

theorem keywordType_dotted (d : Nat) {next : Token}
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind ≠ .kwVoid)
    (hn : scan src t.span.stop .normal ctx.mode = .ok next) (hd : next.kind = .dot) :
    run grammar src (d + 1) .keyword_type ctx pos = .fail .miss := by
  rw [run_keyword_type d, keywordTypeReply, hs]
  dsimp only
  cases primitiveKeywords.find? (fun x => t.kind == x.token) <;> simp [Leaf.keywordReply, hk, hn, hd]

theorem keywordType_hit {d stop : Nat} {n : Node} {tr : Derivation}
    (noProbe : ctx.flags.typeProbe = false)
    (hit : run grammar src (d + 1) .keyword_type ctx pos = .hit n stop tr) :
    ∃ t x, scan src pos .normal ctx.mode = .ok t ∧ x ∈ primitiveKeywords ∧
      t.kind = x.token ∧ t.flags.fixed = false ∧ t.flags.braced = false ∧
      (t.kind = .kwVoid ∨ ∃ u, scan src t.span.stop .normal ctx.mode = .ok u ∧ u.kind ≠ .dot) ∧
      x.hit ctx pos t = .hit n stop tr := by
  rw [run_keyword_type, keywordTypeReply] at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    · contradiction
    next x hx =>
      have hk := List.find?_some hx
      refine ⟨t, x, hs, List.mem_of_find?_eq_some hx, eq_of_beq hk, ?_⟩
      have h : (t.kind = .kwVoid ∨ ∃ u, scan src t.span.stop .normal ctx.mode = .ok u ∧ u.kind ≠ .dot) ∧
          (if t.flags.fixed || t.flags.braced then Reply.fail (.syntaxError t.span.start)
           else x.hit ctx pos t) = .hit n stop tr := by
        by_cases hv : t.kind = .kwVoid
        · exact ⟨.inl hv, by simpa [Leaf.keywordReply, hv, noProbe] using hit⟩
        cases hn : scan src t.span.stop .normal ctx.mode with
        | error => simp [Leaf.keywordReply, hv, hn] at hit
        | ok u =>
          by_cases hd : u.kind = .dot
          · simp [Leaf.keywordReply, hv, hn, hd] at hit
          exact ⟨.inr ⟨u, rfl, hd⟩, by simpa [Leaf.keywordReply, hv, hn, hd, noProbe] using hit⟩
      obtain ⟨guard, he⟩ := h
      cases hf : t.flags.fixed <;> cases hb : t.flags.braced <;> simp [hf, hb] at he
      exact ⟨rfl, rfl, guard, he⟩

end Spec.TypeScript.Full
