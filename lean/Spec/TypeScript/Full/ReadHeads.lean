import Spec.TypeScript.Full.ReadPrimaries

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos : Nat}

def superReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit n stop tr =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      let hit := fun label => markReply .super_expression label pos (.hit n stop tr)
      if t.kind == .leftParen then hit "call"
      else if t.kind == .dot then hit "property"
      else if t.kind == .leftBracket then hit "element"
      else .fail (.syntaxError stop)

theorem run_super_expression (d : Nat) :
    Read.run grammar src (d + 1) .super_expression ctx pos =
      superReply src ctx pos (Read.run grammar src d .super_keyword ctx pos) := by
  let head := fun (next : Body .super_expression Token) =>
    Form.map Prod.fst (.seq (.ref .super_keyword) next)
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
    (.choice (.tag ⟨"call", by decide⟩ (head (nextKind .leftParen)))
      (.choice (.tag ⟨"property", by decide⟩ (head (nextKind .dot)))
        (.tag ⟨"element", by decide⟩ (head (.cut (nextKind .leftBracket)))))) = _
  rw [Doc.eval_choice, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_tag,
    ite_eq_left (by rfl), Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [head, nextKind, Doc.eval]
  cases Read.run grammar src d .super_keyword ctx pos with
  | fail reason => cases reason <;> rfl
  | hit n stop tr =>
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
    | error => simp [superReply, hs, choiceReply, markReply]
    | ok t =>
      cases hc : t.kind == .leftParen <;> cases hp : t.kind == .dot <;>
        cases he : t.kind == .leftBracket <;>
        simp [superReply, hs, hc, hp, he, choiceReply, markReply, Derivation.append]

def importHeadReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwImport then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if next.kind == .leftParen then (importLeaf ⟨"arguments", by decide⟩).hit ctx pos t
        else if next.kind == .less then (importLeaf ⟨"angle", by decide⟩).hit ctx pos t
        else .fail .miss
    else .fail .miss

theorem run_import_head (d : Nat) :
    Read.run grammar src (d + 1) .import_head ctx pos = importHeadReply src ctx pos := by
  let head := fun (kind : TokenKind) =>
    Form.mapWithContext (owner := .import_head) (Out := Value)
      (fun ctx (t, _) => Node.inContext ctx t.span .importKeyword .nil)
      (.seq (tok .kwImport) (nextKind kind))
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
    (.choice (.tag ⟨"arguments", by decide⟩ (head .leftParen))
      (.tag ⟨"angle", by decide⟩ (head .less))) = _
  rw [Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [head, Doc.eval_mapWithContext, tok, nextKind, Doc.eval, importHeadReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwImport
    · cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | error => simp [hk, hs, markReply, choiceReply]
      | ok next =>
        cases hp : next.kind == .leftParen <;> cases ha : next.kind == .less <;>
          simp [hk, hs, hp, ha, markReply, choiceReply, importLeaf, Leaf.hit, Derivation.append]
    · simp [hk, markReply, choiceReply]

end Spec.TypeScript.Full.Read
