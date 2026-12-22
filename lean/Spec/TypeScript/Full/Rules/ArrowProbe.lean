import Spec.TypeScript.Full.Rules.Modifier

namespace Spec.TypeScript.Full

open Initial (tok)

inductive ArrowDecision where
  | declined | possible | definite
  deriving DecidableEq, Repr

def arrowModifier (k : TokenKind) : Bool :=
  k != .kwAsync && (k == staticModifier.token || modifierKeywords.any (·.token == k))

def arrowName (ctx : Initial.Context) (k : TokenKind) : Bool :=
  Initial.NameRole.ordinary.accepts k && ctx.permitsReference k

def arrowNameDecision (ctx : Initial.Context) (first next : TokenKind)
    (afterQuestion : Option TokenKind) : ArrowDecision :=
  if arrowModifier first && arrowName ctx next then
    if next == .kwAs then .declined else .definite
  else if first != .kwThis && !arrowName ctx first then .declined
  else match next with
    | .colon => .definite
    | .question =>
      if afterQuestion.any (fun k => k == .colon || k == .comma || k == .equal || k == .rightParen)
        then .definite else .declined
    | .comma | .equal | .rightParen => .possible
    | _ => .declined

private def arrowFollowing {r} (kind : TokenKind) : Body r (Token × Option TokenKind) :=
  .suffix (fun _ t => t.kind == kind) (.peek .normal)
    (.map (fun (_, t) => t.kind) (.seq (tok kind) (.peek .normal)))

def parenArrowDecision {r : Rule} : Body r ArrowDecision :=
  let empty : Body r ArrowDecision := .map (fun (_, next) =>
    if next.kind == .arrow || next.kind == .colon || next.kind == .leftBrace then .definite
    else .declined) (.seq (tok .rightParen) (.peek .normal))
  let named : Body r ArrowDecision := .mapWithContext (fun ctx (first, next, rest) =>
    arrowNameDecision ctx first.kind next.kind rest)
    (.seq (.name .normal .property) (arrowFollowing .question))
  let other : Body r ArrowDecision := .map (fun t => match t.kind with
    | .leftBrace | .leftBracket => .possible
    | .ellipsis => .definite
    | _ => .declined) (.peek .normal)
  .observe (.map Prod.snd (.seq (tok .leftParen) (.choice empty (.choice named other))))

def tsxArrowDecision (next : TokenKind) (bound : Option TokenKind) : ArrowDecision :=
  match next with
  | .comma | .equal => .definite
  | .kwExtends =>
    if bound.any (fun k => k != .equal && k != .greater && k != .slash)
      then .definite else .declined
  | _ => .declined

def genericArrowDecision {r : Rule} : Body r ArrowDecision :=
  let ts : Body r ArrowDecision := .mapWithContext (fun ctx t =>
    if t.kind == .kwConst || arrowName ctx t.kind then .possible else .declined)
    (.guard (fun ctx _ => ctx.mode == .ts) (.peek .normal))
  let name : Body r Token := .choice (.map Prod.snd (.seq (tok .kwConst) (.name .normal .property)))
    referenceToken
  let tsx : Body r ArrowDecision := .map (fun (_, next, bound) =>
    tsxArrowDecision next.kind bound) (.seq name (arrowFollowing .kwExtends))
  .observe (.map Prod.snd (.seq (tok .less)
    (.choice ts (.choice tsx (.map (fun _ => .declined) .here)))))

end Spec.TypeScript.Full
