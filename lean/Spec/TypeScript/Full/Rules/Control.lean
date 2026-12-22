import Spec.TypeScript.Full.Rules.Branch
import Spec.TypeScript.Full.Rules.Variable

namespace Spec.TypeScript.Full

open Initial (Items opt tok)

def clauseEnd : TokenKind → Bool
  | .kwCase | .kwDefault | .rightBrace => true
  | _ => false

def clauseStatements {r} : Body r (Items Node) :=
  .map Prod.fst (.seq (.ref .statement_list)
    (.validate (fun _ t => if clauseEnd t.kind then none else some t.span.start) (.peek .normal)))

def caseClause : Body .case_clause Node :=
  .tag ⟨"case", by decide⟩ (.mapWithContext (fun ctx (kw, expr, _, items) =>
    Node.inContext ctx ⟨kw.span.start, items.span.stop⟩ .caseClause (.child expr (.many items .nil)))
    (.seq (typeKeyword .kwCase) (.seq statementOperand (.seq (requiredRight .colon) clauseStatements))))

def defaultClause : Body .default_clause Node :=
  .tag ⟨"default", by decide⟩ (.mapWithContext (fun ctx (kw, _, items) =>
    Node.inContext ctx ⟨kw.span.start, items.span.stop⟩ .defaultClause (.many items .nil))
    (.seq (typeKeyword .kwDefault) (.seq (requiredRight .colon) clauseStatements)))

def caseItems : Body .case_block (Items Node) :=
  .map (fun (start, items, stop) => ⟨⟨start, stop⟩, items, false⟩)
    (.seq .here (.seq (.many (.choice (.ref .case_clause) (.ref .default_clause))) .here))

def caseBlock : Body .case_block Node :=
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .caseBlock (.many e.value .nil))
    (.delimited (tok .leftBrace) caseItems (requiredRight .rightBrace)))

def switchStatement : Body .switch_statement Node :=
  .tag ⟨"switch", by decide⟩ (.mapWithContext (fun ctx (kw, test, _, body) =>
    Node.inContext ctx ⟨kw.span.start, body.span.stop⟩ .switchStatement
      (.child test (.child body (.flag false .nil))))
    (.seq (typeKeyword .kwSwitch) (.seq statementCondition
      (.seq (signatureDelimiter .leftBrace) (.ref .case_block)))))

def statementBlock {r} : Body r Node :=
  .map Prod.snd (.seq (signatureDelimiter .leftBrace) (.cut (.ref .block)))

def catchBinding : Body .catch_clause (Option Node) :=
  let decl : Body .catch_clause Node := .choice (variableBinding false) missingExpression
  .map (fun e => some e.value) (.delimited (tok .leftParen) decl (requiredRight .rightParen))

def catchPart (label : Alternative .catch_clause) (param : Body .catch_clause (Option Node)) :
    Body .catch_clause Node :=
  .tag label (.mapWithContext (fun ctx (kw, decl, body) =>
    Node.inContext ctx ⟨kw.span.start, body.span.stop⟩ .catchClause (.optional decl (.child body .nil)))
    (.seq (typeKeyword .kwCatch) (.seq param statementBlock)))

def catchClause : Body .catch_clause Node :=
  .choice (catchPart ⟨"binding", by decide⟩ catchBinding)
    (catchPart ⟨"bare", by decide⟩ (.map (fun _ => none) .here))

def finallyClause : Body .finally_clause Node :=
  .tag ⟨"finally", by decide⟩ (.map Prod.snd (.seq (typeKeyword .kwFinally) statementBlock))

def tryHandlers : Body .try_statement (Option Node × Option Node) :=
  let handler : Body .try_statement (Option Node) := .map Prod.fst
    (.validate (fun _ (caught, t) =>
      if caught.isSome || t.kind == .kwFinally then none else some t.span.start)
      (.seq (opt (.ref .catch_clause)) (.peek .normal)))
  .seq handler (opt (.ref .finally_clause))

def tryStatement : Body .try_statement Node :=
  .tag ⟨"try", by decide⟩ (.mapWithContext (fun ctx (kw, body, (caught, last), stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ .tryStatement
      (.child body (.optional caught (.optional last .nil))))
    (.seq (typeKeyword .kwTry) (.seq statementBlock (.seq tryHandlers .here))))

end Spec.TypeScript.Full
