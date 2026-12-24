import Spec.TypeScript.Full.Rules.TypeProbe

namespace Spec.TypeScript.Full

open Initial (opt tok)

def constructorSuffix : Body .member_expression Suffix :=
  takenSuffix (.choice (memberSuffix ⟨"property", by decide⟩ ⟨"element", by decide⟩
    ⟨"tagged", by decide⟩ ⟨"non_null", by decide⟩)
    (instantiationSuffix ⟨"instantiation", by decide⟩ false))

def memberExpression : Body .member_expression Node :=
  .mapWithContext (fun ctx (head, xs) => xs.foldl (Suffix.apply ctx) head)
    (.seq (.tag ⟨"primary", by decide⟩ (.ref .primary_expression)) (.many constructorSuffix))

def primaryLead (ctx : Initial.Context) : TokenKind → Bool
  | .kwThis | .kwSuper | .kwNull | .kwTrue | .kwFalse | .numericLiteral | .bigIntLiteral
  | .stringLiteral | .templateHead | .noSubstitutionTemplateLiteral | .privateIdentifier
  | .leftParen | .leftBracket | .leftBrace | .kwFunction | .kwClass | .kwNew
  | .at | .slash | .slashAssign => true
  | k => Initial.NameRole.ordinary.accepts k && ctx.permitsReference k

def constructorLead : Body .new_expression Token :=
  .validate (fun ctx t => if t.kind == .eof || primaryLead ctx t.kind then none else some t.span.start)
    (.guard (fun _ t => t.kind != .dot) (.peek .normal))

def constructorEnd : Body .new_expression Token :=
  .validate (fun _ t => if t.kind == .questionDot then some t.span.start else none) (.peek .normal)

def constructorHead : Body .new_expression (Token × Node) :=
  .tag ⟨"constructor", by decide⟩ (.map (fun (kw, _, ctor, _) => (kw, ctor))
    (.seq (tok .kwNew) (.seq constructorLead (.seq (.cut (.ref .member_expression)) constructorEnd))))

def constructorArguments : Body .new_expression Delimited :=
  .tag ⟨"arguments", by decide⟩ (.ref .arguments)

def Node.construct (ctx : Initial.Context) (kw : Token) (ctor : Node) (args : Option Delimited)
    (stop : Nat) : Node :=
  let target := ctor.callTarget none
  .inContext ctx ⟨kw.span.start, stop⟩ .newExpression
    (.child target.1 (.optionalMany target.2 (.optionalMany (args.map Delimited.items) .nil)))

def newExpression : Body .new_expression Node :=
  .mapWithContext (fun ctx ((kw, ctor), args, stop) => Node.construct ctx kw ctor args stop)
    (.seq constructorHead (.seq (opt constructorArguments) .here))

end Spec.TypeScript.Full
