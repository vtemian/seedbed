import Spec.TypeScript.Full.Rules.ModuleAttributes
import Spec.TypeScript.Full.Rules.Unary

namespace Spec.TypeScript.Full

open Initial (opt tok)

def statementOperand {r} : Body r Node :=
  .within .allowIn (.choice (.ref .expression) missingExpression)

def statementCondition {r} : Body r Node :=
  .map (fun e => e.value) (.delimited (requiredRight .leftParen) statementOperand
    (requiredRight .rightParen))

def statementBody {r} : Body r Node :=
  .choice (.ref .statement) missingExpression

def ifHead : Body .if_statement (Token × Node × Node) :=
  .tag ⟨"then", by decide⟩ (.seq (typeKeyword .kwIf) (.seq statementCondition statementBody))

def elseBranch : Body .if_statement Node :=
  .tag ⟨"else", by decide⟩ (.map Prod.snd (.seq (typeKeyword .kwElse) statementBody))

def ifStatement : Body .if_statement Node :=
  .mapWithContext (fun ctx ((kw, test, yes), no) =>
    Node.inContext ctx ⟨kw.span.start, (no.getD yes).span.stop⟩ .ifStatement
      (.child test (.child yes (.optional no .nil))))
    (.seq ifHead (opt elseBranch))

def labelledStatement : Body .labelled_statement Node :=
  .tag ⟨"label", by decide⟩ (.mapWithContext (fun ctx (name, _, body) =>
    Node.inContext ctx ⟨name.span.start, body.span.stop⟩ .labeledStatement
      (.child name (.child body .nil)))
    (.seq (.ref .label_identifier) (.seq (tok .colon) statementBody)))

def jumpValue {r} (operand : Body r Node) : Body r (Option Node) :=
  let sameLine : Body r Token := .guard (fun _ t =>
    (Initial.termination .statement 0 t).isNone) (.peek .normal)
  opt (.map Prod.snd (.seq sameLine operand))

def jump {r} (label : Alternative r) (keyword : TokenKind) (operand : Body r Node)
    (kind : Kind) (fields : Option Node → Fields Node kind.layout) : Body r Node :=
  .tag label (.mapWithContext (fun ctx (kw, value, stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ kind (fields value))
    (.seq (typeKeyword keyword) (.seq (jumpValue operand) (checkedStop (.ref .terminator)))))

def breakStatement : Body .break_statement Node :=
  jump ⟨"jump", by decide⟩ .kwBreak (.ref .label_identifier)
    .breakStatement (fun n => .optional n .nil)

def continueStatement : Body .continue_statement Node :=
  jump ⟨"jump", by decide⟩ .kwContinue (.ref .label_identifier)
    .continueStatement (fun n => .optional n .nil)

def returnStatement : Body .return_statement Node :=
  jump ⟨"return", by decide⟩ .kwReturn statementOperand
    .returnStatement (fun n => .optional n .nil)

def throwPart (label : Alternative .throw_statement) (line : Bool) : Body .throw_statement Node :=
  let keyword : Body .throw_statement Token := .map Prod.fst
    (.seq (typeKeyword .kwThrow) (.guard (fun _ t => t.precedingLineBreak == line) (.peek .normal)))
  let missing : Body .throw_statement Node :=
    .mapWithContext (fun ctx p => Node.inContext ctx ⟨p, p⟩ .identifier (.derived .nil)) .here
  .tag label (.mapWithContext (fun ctx (kw, expr, stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ .throwStatement (.child expr .nil))
    (.seq keyword (.seq (if line then missing else statementOperand) (checkedStop (.ref .terminator)))))

def throwStatement : Body .throw_statement Node :=
  .choice (throwPart ⟨"expression", by decide⟩ false) (throwPart ⟨"line_break", by decide⟩ true)

def withStatement : Body .with_statement Node :=
  .tag ⟨"body", by decide⟩ (.mapWithContext (fun ctx (kw, expr, body) =>
    Node.inContext ctx ⟨kw.span.start, body.span.stop⟩ .withStatement (.child expr (.child body .nil)))
    (.seq (typeKeyword .kwWith) (.seq statementCondition (.within .withStatement statementBody))))

def debuggerStatement : Body .debugger_statement Node :=
  .tag ⟨"debugger", by decide⟩ (.mapWithContext (fun ctx (kw, stop) =>
    Node.inContext ctx ⟨kw.span.start, stop⟩ .debuggerStatement .nil)
    (.seq (typeKeyword .kwDebugger) (checkedStop (.ref .terminator))))

end Spec.TypeScript.Full
