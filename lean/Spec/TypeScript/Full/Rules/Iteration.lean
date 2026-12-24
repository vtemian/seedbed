import Spec.TypeScript.Full.Rules.Branch
import Spec.TypeScript.Full.Rules.Variable

namespace Spec.TypeScript.Full

open Initial (opt tok)

def whileStatement : Body .while_statement Node :=
  .tag ⟨"loop", by decide⟩ (.mapWithContext (fun ctx (kw, test, body) =>
    Node.inContext ctx ⟨kw.span.start, body.span.stop⟩ .whileStatement (.child test (.child body .nil)))
    (.seq (typeKeyword .kwWhile) (.seq statementCondition statementBody)))

def doStatement : Body .do_statement Node :=
  .tag ⟨"loop", by decide⟩ (.mapWithContext (fun ctx (kw, body, _, test, term) =>
    Node.inContext ctx ⟨kw.span.start, term.stop⟩ .doStatement (.child body (.child test .nil)))
    (.seq (typeKeyword .kwDo) (.seq statementBody (.seq (moduleKeyword .kwWhile)
      (.seq statementCondition (.ref .do_while_terminator))))))

def forDeclarationLead : Body .for_binding Token :=
  .choice (tok .kwVar) (.choice (tok .kwLet) (.choice (tok .kwConst)
    (.choice (resourceLead true) awaitUsingLead)))

def restoreListFlags (ctx : Initial.Context) : Node → Node
  | .mk span kind fields flags =>
    .mk span kind fields { flags with disallowIn := !ctx.flags.allowIn }

def forBinding : Body .for_binding Node :=
  .tag ⟨"declaration", by decide⟩ (.mapWithContext (fun ctx (_, decls) => restoreListFlags ctx decls)
    (.seq (.look forDeclarationLead) (.cut (.within .disallowIn (.ref .declaration_list)))))

def forInit : Body .for_init Node :=
  .choice (.tag ⟨"binding", by decide⟩ (.ref .for_binding))
    (.tag ⟨"expression", by decide⟩ (.within .disallowIn (.ref .expression)))

structure ForHead where
  keyword : Token
  awaited : Option Node
  initial : Option Node
  boundary : Token

def forKind (awaited : Bool) : TokenKind → Option Kind
  | .kwOf => some .forOfStatement
  | .kwIn => if awaited then none else some .forInStatement
  | .semicolon => if awaited then none else some .forStatement
  | _ => none

def ForHead.valid (h : ForHead) : Bool :=
  (h.initial.isSome || h.boundary.kind == .semicolon) &&
    (forKind h.awaited.isSome h.boundary.kind).isSome

def forHead : Body .for_statement ForHead :=
  let modifier : Body .for_statement Node := .mapWithContext (fun ctx t =>
    Node.inContext ctx t.span .awaitKeyword .nil) (typeKeyword .kwAwait)
  .tag ⟨"head", by decide⟩ (.validate (fun _ h => if h.valid then none else some h.boundary.span.start)
    (.map (fun (kw, aw, _, init, t) => ⟨kw, aw, init, t⟩)
      (.seq (typeKeyword .kwFor) (.seq (opt modifier) (.seq (requiredRight .leftParen)
        (.seq (opt (.ref .for_init)) (.peek .normal)))))))

inductive ForTail where
  | classic (test increment : Option Node)
  | keys (expr : Node)
  | values (expr : Node)

def ForTail.kind : ForTail → Kind
  | .classic .. => .forStatement
  | .keys _ => .forInStatement
  | .values _ => .forOfStatement

def classicTail : Body .for_statement ForTail :=
  let expr : Body .for_statement (Option Node) := opt (.within .allowIn (.ref .expression))
  let second : Body .for_statement Initial.Terminator :=
    .map Prod.snd (.seq (signatureDelimiter .semicolon) (.ref .for_separator))
  .map (fun (_, test, _, step) => .classic test step)
    (.seq (.ref .for_separator) (.seq expr (.seq second expr)))

def forPart (label : Alternative .for_statement) (part : Body .for_statement ForTail) :
    Body .for_statement (ForTail × Node) :=
  .tag label (.map (fun (tail, _, body) => (tail, body))
    (.seq part (.seq (requiredRight .rightParen) statementBody)))

def forTail : Body .for_statement (ForTail × Node) :=
  let keys : Body .for_statement ForTail :=
    .map (fun (_, expr) => .keys expr) (.seq (typeKeyword .kwIn) statementOperand)
  let values : Body .for_statement ForTail :=
    .map (fun (_, expr) => .values expr) (.seq (typeKeyword .kwOf)
      (.within .allowIn (.within .freshAssignment
        (.choice (.ref .assignment_expression) missingExpression))))
  .choice (forPart ⟨"classic", by decide⟩ classicTail)
    (.choice (forPart ⟨"in", by decide⟩ keys) (forPart ⟨"of", by decide⟩ values))

def ForHead.build (h : ForHead) (ctx : Initial.Context) (tail : ForTail) (body : Node) : Node :=
  let span := Span.mk h.keyword.span.start body.span.stop
  match tail with
  | .classic test step => Node.inContext ctx span .forStatement
      (.optional h.initial (.optional test (.optional step (.child body .nil))))
  | .keys expr => Node.inContext ctx span .forInStatement
      (.child (h.initial.getD expr) (.child expr (.child body .nil)))
  | .values expr => Node.inContext ctx span .forOfStatement
      (.optional h.awaited (.child (h.initial.getD expr) (.child expr (.child body .nil))))

def forStatement : Body .for_statement Node :=
  .mapWithContext (fun ctx (h, tail, body) => h.build ctx tail body)
    (.guard (fun _ (h, tail, _) => forKind h.awaited.isSome h.boundary.kind == some tail.kind)
      (.seq forHead forTail))

def iterationStatement : Body .iteration_statement Node :=
  .choice (.tag ⟨"while", by decide⟩ (.ref .while_statement))
    (.choice (.tag ⟨"do", by decide⟩ (.ref .do_statement))
      (.tag ⟨"for", by decide⟩ (.ref .for_statement)))

end Spec.TypeScript.Full
