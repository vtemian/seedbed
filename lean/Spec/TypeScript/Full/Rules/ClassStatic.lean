import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

open Initial (tok)

def semicolonElement : Body .semicolon_element Node :=
  .tag ⟨"semicolon", by decide⟩ (.mapWithContext (fun ctx t =>
    Node.inContext ctx t.span .semicolonClassElement .nil) (tok .semicolon))

def staticBlock : Body .static_block Node :=
  let lead : Body .static_block Unit := .look (.seq (tok .kwStatic) (tok .leftBrace))
  .tag ⟨"block", by decide⟩ (.mapWithContext (fun ctx (_, kw, block) =>
    Node.inContext ctx ⟨kw.span.start, block.span.stop⟩ .classStaticBlockDeclaration
      (.optionalMany none (.child block .nil)))
    (.seq lead (.seq (typeKeyword .kwStatic) (.cut (.within .staticBlock (.ref .block))))))

theorem staticBlock_flags (ctx : Initial.Context) :
    let inner := ctx.enter .staticBlock
    inner.flags.yieldContext = false ∧ inner.flags.awaitContext = true ∧
    inner.flags.allowReturn = false ∧ inner.flags.strict = ctx.flags.strict :=
  ⟨rfl, rfl, rfl, rfl⟩

end Spec.TypeScript.Full
