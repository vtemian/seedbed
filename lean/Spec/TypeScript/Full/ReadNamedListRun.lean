import Spec.TypeScript.Full.ReadSeparated
import Spec.TypeScript.Full.ReadNamedRestRun

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d stop : Nat} {importing : Bool}
  {tr : Derivation} {r : Rule}

def namedItemsReply (src : Input) (ctx : Context) (pos d : Nat) (importing : Bool) :
    Reply (Items Node) :=
  match namedEntryReply src ctx pos d importing with
  | .fail .miss => .hit ⟨⟨pos, pos⟩, [], false⟩ pos {}
  | .fail reason => .fail reason
  | .hit value next first =>
    prependReply first (namedRest src ctx next d importing pos [value] (src.length - next + 1))

theorem namedItemsReply_committed : namedItemsReply src ctx pos d importing ≠ .fail .miss := by
  unfold namedItemsReply
  cases namedEntryReply src ctx pos d importing with
  | fail reason => cases reason <;> simp
  | hit value next first =>
    dsimp only
    cases hr : namedRest src ctx next d importing pos [value] (src.length - next + 1) with
    | hit => simp [prependReply]
    | fail reason =>
      cases reason <;> simp [prependReply]
      exact namedRest_committed hr

theorem eval_namedItems :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
      (.commaItems (namedMember (r := r) importing) true true) =
      namedItemsReply src ctx pos d importing := by
  rw [Doc.eval_commaItems, Form.separated1, Doc.eval, Doc.eval, eval_namedEntry (src := src), namedItemsReply]
  cases namedEntryReply src ctx pos d importing with
  | fail reason => cases reason <;> rfl
  | hit value next first =>
    dsimp only
    rw [Doc.eval, eval_namedPairs (src := src), namedRest]
    cases hg : gather (namedPairReply src ctx d importing) next (src.length - next + 1) with
    | fail reason =>
      cases reason
      case miss => exact False.elim (namedGather_committed hg)
      all_goals rfl
    | hit pairs last more =>
      simp only [Form.trailing, ↓reduceIte, Doc.eval_opt, eval_namedCommaToken (src := src)]
      cases namedCommaToken src ctx last with
      | fail reason => cases reason <;> rfl
      | hit => rfl

theorem namedItemsReply_span {items : Items Node}
    (hit : namedItemsReply src ctx pos d importing = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ :=
  (Doc.commaItems_span ((eval_namedItems (src := src) (r := .named_imports)).trans hit)).1

def namedFinish (src : Input) (ctx : Context) (importing : Bool) (start : Nat)
    (items : Items Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop .normal with
  | .error e => .fail (.lexical e)
  | .ok right =>
    if right.kind = .rightBrace then
      let span : Span := ⟨start, right.span.stop⟩
      let node := if importing then Node.inContext ctx span .namedImports (.many items .nil)
        else Node.inContext ctx span .namedExports (.many items .nil)
      .hit node right.span.stop {tokens := [right]}
    else .fail (.syntaxError right.span.start)

theorem namedFinish_committed {start : Nat} {items : Items Node} :
    namedFinish src ctx importing start items ≠ .fail .miss := by
  unfold namedFinish
  split
  · simp
  split <;> simp

def namedListReply (src : Input) (ctx : Context) (pos d : Nat) (importing : Bool) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = .leftBrace then
      match namedItemsReply src ctx left.span.stop d importing with
      | .fail reason => .fail reason
      | .hit items _ body =>
        markReply (if importing then .named_imports else .named_exports) "braces" pos
          (prependReply {tokens := [left]}
            (prependReply body (namedFinish src ctx importing left.span.start items)))
    else .fail .miss

private theorem eval_namedClose :
    Doc.eval (owner := r) src.entry src.bytes (Read.run grammar src d) ctx pos (.cut (requiredRight .rightBrace)) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok right =>
        if right.kind = .rightBrace then .hit right right.span.stop {tokens := [right]}
        else .fail (.syntaxError right.span.start) := by
  rw [Doc.eval_cut, requiredRight]
  simp only [tok, Doc.eval]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases hk : t.kind = .rightBrace <;> simp [hs, hk, cutReply, Derivation.append]

private def namedBraces (label : Alternative r) (importing : Bool) : Body r Node :=
  .tag label (.mapWithContext (fun ctx e =>
    if importing then Node.inContext ctx e.span .namedImports (.many e.value .nil)
    else Node.inContext ctx e.span .namedExports (.many e.value .nil))
    (.delimited (tok .leftBrace) (.commaItems (namedMember importing) true true)
      (requiredRight .rightBrace)))

private theorem eval_namedBraces (label : Alternative r)
    (active : enabled r label ctx = true) (hl : label.val = "braces")
    (hr : r = if importing then Rule.named_imports else .named_exports) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (namedBraces label importing) =
      namedListReply src ctx pos d importing := by
  rw [namedBraces, Doc.eval_tag, ite_eq_left active, hl, hr, Doc.eval_mapWithContext,
    Form.delimited, Doc.eval, Doc.eval, tok, Doc.eval, namedListReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = .leftBrace
    · have he : left.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      rw [Doc.eval, Doc.eval_cut, eval_namedItems (src := src)]
      cases hi : namedItemsReply src ctx left.span.stop d importing with
      | fail reason =>
        cases reason
        case miss => exact False.elim (namedItemsReply_committed hi)
        all_goals rfl
      | hit items next body =>
        simp only [cutReply, eval_namedClose (src := src), namedFinish, namedItemsReply_span hi]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
        | error => rfl
        | ok right => by_cases ht : right.kind = .rightBrace <;> simp only [ht, ↓reduceIte] <;> rfl
    · simp [hk, markReply]

theorem run_named_imports (d : Nat) :
    Read.run grammar src (d + 1) .named_imports ctx pos = namedListReply src ctx pos d true := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (namedBraces (r := .named_imports)
    ⟨"braces", by decide⟩ true) = _
  exact eval_namedBraces (src := src) _ rfl rfl rfl

theorem run_named_exports (d : Nat) :
    Read.run grammar src (d + 1) .named_exports ctx pos = namedListReply src ctx pos d false := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (namedBraces (r := .named_exports)
    ⟨"braces", by decide⟩ false) = _
  exact eval_namedBraces (src := src) _ rfl rfl rfl

end Spec.TypeScript.Full.Read
