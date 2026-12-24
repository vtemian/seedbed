import Spec.TypeScript.Full.ReadCombinators
import Spec.TypeScript.Full.TypeKeywordEval

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

theorem thisType_result :
    Doc.eval src.entry src.bytes call ctx pos thisType =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error d => .fail (.lexical d)
      | .ok t =>
        if t.kind ≠ .kwThis then .fail .miss
        else if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else .hit (Node.inContext ctx t.span .thisType .nil) t.span.stop
          ⟨[t], [⟨.this_type, "this", pos, t.span.stop⟩]⟩ := by
  rw [thisType, typeKeywordLeaf, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, tok, hs, markReply]
  | ok t =>
    by_cases hk : t.kind = .kwThis
    · by_cases escaped : ctx.flags.typeProbe = false ∧ (t.flags.fixed = true ∨ t.flags.braced = true) <;>
        simp [Doc.eval, tok, hs, hk, escaped, markReply]
    · simp [Doc.eval, tok, hs, hk, markReply]

def keywordReply {r} (leaf : Leaf r) (src : Input) (ctx : Context) (pos : Nat)
    (t : Token) (noDot : Bool) : Reply Node :=
  let matched := if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
      Reply.fail (.syntaxError t.span.start)
    else leaf.hit ctx pos t
  if noDot then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | .error d => .fail (.lexical d)
    | .ok next => if next.kind = .dot then .fail .miss else matched
  else matched

theorem typeKeywordLeaf_result {r : Rule} {leaf : Leaf r} (noDot : Bool) (ha : leaf.active ctx)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (typeKeywordLeaf leaf noDot) =
      if t.kind = leaf.token then keywordReply leaf src ctx pos t noDot else .fail .miss := by
  by_cases hk : t.kind = leaf.token
  · cases noDot
    · simp [typeKeywordLeaf, keywordReply, Leaf.hit, Form.mapWithContext, Doc.eval, ha.1, ha.2,
        tok, hs, hk, Derivation.append]
      by_cases he : ctx.flags.typeProbe = false ∧ (t.flags.fixed = true ∨ t.flags.braced = true) <;>
        simp [he]
    · cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | error => simp [typeKeywordLeaf, keywordReply, Form.mapWithContext, Doc.eval, ha.1, ha.2, tok, hs, hk, hn]
      | ok next =>
        by_cases hd : next.kind = .dot <;> simp [typeKeywordLeaf, keywordReply, Leaf.hit,
          Form.mapWithContext, Doc.eval, ha.1, ha.2, tok, hs, hk, hn, hd, Derivation.append]
        by_cases he : ctx.flags.typeProbe = false ∧ (t.flags.fixed = true ∨ t.flags.braced = true) <;>
          simp [he]
  · cases noDot <;> simp [typeKeywordLeaf, Form.mapWithContext, Doc.eval, ha.1, tok, hs, hk]

private theorem dottedKeywords_active (ctx : Context) : ∀ x ∈ dottedKeywords, x.active ctx := by
  simp only [dottedKeywords, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩

private theorem keywordChoices {xs : List (Leaf .keyword_type)}
    (ha : ∀ x ∈ xs, x.active ctx) (nd : ((xs ++ [voidType]).map Leaf.token).Nodup)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (xs.foldr (fun x rest => .choice (typeKeywordLeaf x true) rest)
      (typeKeywordLeaf voidType)) =
      match (xs ++ [voidType]).find? (fun x => t.kind == x.token) with
      | none => .fail .miss
      | some x => keywordReply x src ctx pos t (t.kind != .kwVoid) := by
  induction xs with
  | nil =>
    rw [List.foldr_nil, typeKeywordLeaf_result _ ⟨rfl, by decide⟩ hs]
    by_cases h : t.kind = .kwVoid <;>
      simp [show voidType.token = .kwVoid from rfl, h]
  | cons x xs ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at nd
    have tail := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy)) nd.2
    rw [List.foldr_cons, Doc.eval_choice, typeKeywordLeaf_result _ (ha x (by simp)) hs,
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
      cases keywordReply x src ctx pos t true with
      | hit => rfl
      | fail reason => cases reason <;> rfl
    · have hne : (t.kind == x.token) = false := by simp [hk]
      rw [ite_eq_right hk, hne]
      rfl

def keywordTypeReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error d => .fail (.lexical d)
  | .ok t =>
    match primitiveKeywords.find? (fun x => t.kind == x.token) with
    | none => .fail .miss
    | some x => keywordReply x src ctx pos t (t.kind != .kwVoid)

theorem run_keyword_type (d : Nat) :
    Read.run grammar src (d + 1) .keyword_type ctx pos = keywordTypeReply src ctx pos := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos keywordType = _
  unfold keywordTypeReply
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp only [keywordType, dottedKeywords, List.foldr_cons, typeKeywordLeaf, Doc.eval,
      Form.mapWithContext, tok, ite_true, hs]
    rfl
  | ok t =>
    exact keywordChoices (call := Read.run grammar src d) (dottedKeywords_active ctx)
      primitiveKeywords_distinct hs

theorem run_keyword_type_select (d : Nat) :
    Read.run grammar src (d + 1) .keyword_type ctx pos =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        match primitiveSelect t.kind with
        | none => .fail .miss
        | some x => keywordReply x src ctx pos t (t.kind != .kwVoid) :=
  run_keyword_type d

def thisTypeReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwThis then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else .hit (Node.inContext ctx t.span .thisType .nil) t.span.stop
        ⟨[t], [⟨.this_type, "this", pos, t.span.stop⟩]⟩
    else .fail .miss

theorem run_this_type (d : Nat) :
    Read.run grammar src (d + 1) .this_type ctx pos = thisTypeReply src ctx pos := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos thisType = _
  rw [thisType_result, thisTypeReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases hk : t.kind = .kwThis <;> simp [hk]

theorem eval_typeKeyword {r : Rule} (k : TokenKind) (hn : k ≠ .eof) :
    Doc.eval src.entry src.bytes call ctx pos (typeKeyword (r := r) k) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = k then
          if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
            .fail (.syntaxError t.span.start)
          else .hit t t.span.stop { tokens := [t] }
        else .fail .miss := by
  rw [typeKeyword, Doc.eval, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = k
    · have he : t.kind ≠ .eof := fun h => hn (hk.symm.trans h)
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;> rfl
    · simp [hk]

def asyncArrowHeadReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwAsync then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else
        match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
        | .error e => .fail (.lexical e)
        | .ok next =>
          if next.precedingLineBreak then .fail .miss
          else .hit (Node.inContext ctx t.span .asyncKeyword .nil) t.span.stop
            ⟨[t], [⟨.async_arrow_head, "async", pos, t.span.stop⟩]⟩
    else .fail .miss

theorem run_async_arrow_head (d : Nat) :
    Read.run grammar src (d + 1) .async_arrow_head ctx pos = asyncArrowHeadReply src ctx pos := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos asyncArrowHead = _
  rw [asyncArrowHead, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval,
    eval_typeKeyword .kwAsync (by decide), asyncArrowHeadReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwAsync
    · simp only [ite_eq_left hk]
      by_cases he : (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) = true
      · simp only [ite_eq_left he, markReply]
      · simp only [ite_eq_right he, Doc.eval]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
        | error => rfl
        | ok next =>
          dsimp only
          by_cases hl : next.precedingLineBreak = true <;> simp [hl, markReply, Derivation.append]
    · simp [hk, markReply]

end Spec.TypeScript.Full.Read
