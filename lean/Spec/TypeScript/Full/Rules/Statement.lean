import Spec.TypeScript.Full.Rules.Declaration
import Spec.TypeScript.Full.Rules.Expression

namespace Spec.TypeScript.Full

open Initial (Items tok)

def emptyStatement : Body .empty_statement Node :=
  .tag ⟨"semicolon", by decide⟩ (.mapWithContext (fun ctx t =>
    Node.inContext ctx t.span .emptyStatement .nil) (tok .semicolon))

def statementExpressionStart : Body .expression_statement Unit :=
  let first : Body .expression_statement Token := .guard (fun _ t =>
    t.kind != .leftBrace && t.kind != .kwFunction && t.kind != .kwClass && t.kind != .at) (.peek .normal)
  .map (fun _ => ()) (.seq first (.seq expressionStart (.negative (.seq referenceToken (tok .colon)))))

def expressionStatement : Body .expression_statement Node :=
  .tag ⟨"value", by decide⟩ (.mapWithContext (fun ctx (_, expr, stop) =>
    Node.inContext ctx ⟨expr.span.start, stop⟩ .expressionStatement (.child expr .nil))
    (.seq statementExpressionStart
      (.seq (.within .allowIn (.ref .expression)) (checkedStop (.ref .terminator)))))

def statement : Body .statement Node :=
  let choices : List (Body .statement Node) :=
    [.tag ⟨"empty", by decide⟩ (.ref .empty_statement),
     .tag ⟨"block", by decide⟩ (.ref .block),
     .tag ⟨"variable", by decide⟩ (.ref .variable_statement),
     .tag ⟨"declaration", by decide⟩ (.ref .declaration),
     .tag ⟨"if", by decide⟩ (.ref .if_statement),
     .tag ⟨"label", by decide⟩ (.ref .labelled_statement),
     .tag ⟨"break", by decide⟩ (.ref .break_statement),
     .tag ⟨"continue", by decide⟩ (.ref .continue_statement),
     .tag ⟨"return", by decide⟩ (.ref .return_statement),
     .tag ⟨"throw", by decide⟩ (.ref .throw_statement),
     .tag ⟨"with", by decide⟩ (.ref .with_statement),
     .tag ⟨"debugger", by decide⟩ (.ref .debugger_statement),
     .tag ⟨"iteration", by decide⟩ (.ref .iteration_statement),
     .tag ⟨"switch", by decide⟩ (.ref .switch_statement),
     .tag ⟨"try", by decide⟩ (.ref .try_statement)]
  choices.foldr (fun part rest => .choice part rest)
    (.tag ⟨"expression", by decide⟩ (.ref .expression_statement))

def statementModifier : TokenKind → Bool
  | .kwAccessor | .kwPublic | .kwPrivate | .kwProtected | .kwStatic | .kwReadonly => true
  | _ => false

def statementListStart : Body .statement_list_item Unit :=
  let word : Body .statement_list_item Token := .name .normal .property
  let pair := Initial.Form.seq (.guard (fun _ t => statementModifier t.kind) word)
    (.guard (fun _ t => !t.precedingLineBreak && propertyWord t) (.peek .normal))
  .choice (.negative pair) declarationStart

def statementListItem : Body .statement_list_item Node :=
  .tag ⟨"statement", by decide⟩ (.map Prod.snd (.seq statementListStart (.ref .statement)))

def statementList : Body .statement_list (Items Node) :=
  .tag ⟨"items", by decide⟩ (.map (fun (start, items, stop) => ⟨⟨start, stop⟩, items, false⟩)
    (.seq .here (.seq (.many (.ref .statement_list_item)) .here)))

def block : Body .block Node :=
  let body : Body .block (Initial.Enclosed (Token × Items Node)) :=
    .delimited (tok .leftBrace) (.seq (.peek .normal) (.ref .statement_list)) (requiredRight .rightBrace)
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx (e, _) =>
    Node.inContext ctx e.span .block (.many e.value.2 (.flag e.value.1.precedingLineBreak .nil)))
    (.seq body (.validate (fun _ t => if t.kind == .equal then some t.span.start else none) (.peek .normal))))

def moduleBlock : Body .module_block Node :=
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .moduleBlock (.many e.value .nil))
    (.delimited (tok .leftBrace) (.ref .statement_list) (requiredRight .rightBrace)))

end Spec.TypeScript.Full
