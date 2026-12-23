import Spec.TypeScript.Eval
import Spec.TypeScript.Full.Rules.Arrow

namespace Spec.TypeScript.Full

open Initial

def arrowFollowingTokens (src : Source) (ctx : Context) (pos : Nat) (marker : TokenKind) :
    Except Diagnostic (TokenKind × Option TokenKind) :=
  match scan src pos .normal ctx.mode with
  | .error e => .error e
  | .ok next =>
    if next.kind = marker then
      match scan src next.span.stop .normal ctx.mode with
      | .error e => .error e
      | .ok after => .ok (next.kind, some after.kind)
    else .ok (next.kind, none)

def parenArrowAt (src : Source) (ctx : Context) (pos : Nat) : Except Diagnostic ArrowDecision :=
  match scan src pos .normal ctx.mode with
  | .error e => .error e
  | .ok first =>
    if first.kind = .rightParen then
      match scan src first.span.stop .normal ctx.mode with
      | .error e => .error e
      | .ok next => .ok (if next.kind == .arrow || next.kind == .colon || next.kind == .leftBrace
          then .definite else .declined)
    else if NameRole.property.accepts first.kind then
      match arrowFollowingTokens src ctx first.span.stop .question with
      | .error e => .error e
      | .ok (next, rest) => .ok (arrowNameDecision ctx first.kind next rest)
    else .ok (match first.kind with
      | .leftBrace | .leftBracket => .possible
      | .ellipsis => .definite
      | _ => .declined)

def tsxArrowAfter (src : Source) (ctx : Context) (pos : Nat) : Except Diagnostic ArrowDecision :=
  match arrowFollowingTokens src ctx pos .kwExtends with
  | .error e => .error e
  | .ok (next, bound) => .ok (tsxArrowDecision next bound)

def genericArrowAt (src : Source) (ctx : Context) (pos : Nat) : Except Diagnostic ArrowDecision :=
  match scan src pos .normal ctx.mode with
  | .error e => .error e
  | .ok first =>
    if ctx.mode == .ts then
      .ok (if first.kind == .kwConst || arrowName ctx first.kind then .possible else .declined)
    else if first.kind = .kwConst then
      match scan src first.span.stop .normal ctx.mode with
      | .error e => .error e
      | .ok name =>
        if NameRole.property.accepts name.kind then tsxArrowAfter src ctx name.span.stop
        else .ok .declined
    else if arrowName ctx first.kind then tsxArrowAfter src ctx first.span.stop
    else .ok .declined

def arrowProbeReply (src : Source) (ctx : Context) (pos : Nat) (generic : Bool) :
    ScanResult → Reply ArrowDecision
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = (if generic then .less else .leftParen) then
      match (if generic then genericArrowAt src ctx left.span.stop
             else parenArrowAt src ctx left.span.stop) with
      | .error e => .fail (.lexical e)
      | .ok result => .hit result pos {}
    else .fail .miss

def arrowDecisionReply (src : Source) (ctx : Context) (pos : Nat) (isAsync generic : Bool) :
    Reply ArrowDecision :=
  let first := scan src pos .normal ctx.mode
  if isAsync then
    match first with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .kwAsync then
        match scan src t.span.stop .normal ctx.mode with
        | .error e => .fail (.lexical e)
        | .ok left =>
          if left.precedingLineBreak then .fail .miss else arrowProbeReply src ctx pos generic (.ok left)
      else .fail .miss
  else arrowProbeReply src ctx pos generic first

end Spec.TypeScript.Full
