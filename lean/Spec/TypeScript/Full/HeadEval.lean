import Spec.TypeScript.Full.LiteralEval
import Spec.TypeScript.Combinators

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat}

def thisLeaf : Leaf .this_expression :=
  ⟨⟨"keyword", by decide⟩, .kwThis, .thisKeyword, fun _ => .nil⟩

def superLeaf : Leaf .super_keyword :=
  ⟨⟨"token", by decide⟩, .kwSuper, .superKeyword, fun _ => .nil⟩

theorem run_this_expression (d : Nat) :
    run grammar src (d + 1) .this_expression ctx pos =
      thisLeaf.read ctx pos (scan src pos .normal ctx.mode) :=
  eval_leaf .normal (leaf := thisLeaf) ⟨rfl, by decide⟩

theorem run_super_keyword (d : Nat) :
    run grammar src (d + 1) .super_keyword ctx pos =
      superLeaf.read ctx pos (scan src pos .normal ctx.mode) :=
  eval_leaf .normal (leaf := superLeaf) ⟨rfl, by decide⟩

def superReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit n stop tr =>
    match scan src stop .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      let hit := fun label => markReply .super_expression label pos (.hit n stop tr)
      if t.kind == .leftParen then hit "call"
      else if t.kind == .dot then hit "property"
      else if t.kind == .leftBracket then hit "element"
      else .fail (.syntaxError stop)

theorem run_super_expression (d : Nat) :
    run grammar src (d + 1) .super_expression ctx pos =
      superReply src ctx pos (run grammar src d .super_keyword ctx pos) := by
  let head := fun (next : Body .super_expression Token) =>
    Form.map Prod.fst (.seq (.ref .super_keyword) next)
  change eval src (run grammar src d) ctx pos
    (.choice (.tag ⟨"call", by decide⟩ (head (nextKind .leftParen)))
      (.choice (.tag ⟨"property", by decide⟩ (head (nextKind .dot)))
        (.tag ⟨"element", by decide⟩ (head (.cut (nextKind .leftBracket)))))) = _
  rw [eval_choice, eval_choice, eval_tag, ite_eq_left (by rfl), eval_tag,
    ite_eq_left (by rfl), eval_tag, ite_eq_left (by rfl)]
  simp only [head, nextKind, eval]
  cases run grammar src d .super_keyword ctx pos with
  | fail reason => cases reason <;> rfl
  | hit n stop tr =>
    cases hs : scan src stop .normal ctx.mode with
    | error => simp [superReply, hs, choiceReply, markReply]
    | ok t =>
      cases hc : t.kind == .leftParen <;> cases hp : t.kind == .dot <;>
        cases he : t.kind == .leftBracket <;>
        simp [superReply, hs, hc, hp, he, choiceReply, markReply, Derivation.append]

def importLeaf (label : Alternative .import_head) : Leaf .import_head :=
  ⟨label, .kwImport, .importKeyword, fun _ => .nil⟩

def importHeadReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwImport then
      match scan src t.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if next.kind == .leftParen then (importLeaf ⟨"arguments", by decide⟩).hit ctx pos t
        else if next.kind == .less then (importLeaf ⟨"angle", by decide⟩).hit ctx pos t
        else .fail .miss
    else .fail .miss

theorem run_import_head (d : Nat) :
    run grammar src (d + 1) .import_head ctx pos = importHeadReply src ctx pos := by
  let head := fun (kind : TokenKind) =>
    Form.mapWithContext (owner := .import_head) (Out := Value)
      (fun ctx (t, _) => Node.inContext ctx t.span .importKeyword .nil)
      (.seq (tok .kwImport) (nextKind kind))
  change eval src (run grammar src d) ctx pos
    (.choice (.tag ⟨"arguments", by decide⟩ (head .leftParen))
      (.tag ⟨"angle", by decide⟩ (head .less))) = _
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_tag, ite_eq_left (by rfl)]
  simp only [head, eval_mapWithContext, tok, nextKind, eval, importHeadReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwImport
    · cases hs : scan src t.span.stop .normal ctx.mode with
      | error => simp [hk, hs, markReply, choiceReply]
      | ok next =>
        cases hp : next.kind == .leftParen <;> cases ha : next.kind == .less <;>
          simp [hk, hs, hp, ha, markReply, choiceReply, importLeaf, Leaf.hit, Derivation.append]
    · simp [hk, markReply, choiceReply]

end Spec.TypeScript.Full
