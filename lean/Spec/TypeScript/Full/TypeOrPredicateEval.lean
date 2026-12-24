import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

def namedPredicateStart (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok name =>
    NameRole.ordinary.accepts name.kind && ctx.permitsReference name.kind &&
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes name.span.stop .normal with
      | .error _ => false
      | .ok keyword => keyword.kind == .kwIs && !keyword.precedingLineBreak

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

theorem predicateAhead_result {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos predicateAhead =
      if namedPredicateStart src ctx pos then .hit () pos {} else .fail .miss := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [predicateAhead, Doc.eval, referenceToken, namedPredicateStart, hs, Failure.speculate]
  | ok name =>
    by_cases hn : NameRole.ordinary.accepts name.kind = true
    · have hne := NameRole.accepts_ne_eof hn
      cases hp : ctx.permitsReference name.kind with
      | false =>
        simp [predicateAhead, Doc.eval, referenceToken, namedPredicateStart, hs, hn, hne, hp, jsxEscape,
          Failure.speculate]
      | true =>
        cases hk : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes name.span.stop .normal with
        | error =>
          simp [predicateAhead, Doc.eval, referenceToken, tok, namedPredicateStart, hs, hn, hne, hp, hk,
            jsxEscape, Failure.speculate]
        | ok kw =>
          by_cases hi : kw.kind = .kwIs
          · cases hb : kw.precedingLineBreak <;>
              simp [predicateAhead, Doc.eval, referenceToken, tok, namedPredicateStart, hs, hn, hne, hp, hk,
                hi, hb, jsxEscape, Failure.speculate]
          · simp [predicateAhead, Doc.eval, referenceToken, tok, namedPredicateStart, hs, hn, hne, hp, hk,
              hi, jsxEscape, Failure.speculate]
    · simp [predicateAhead, Doc.eval, referenceToken, namedPredicateStart, hs, hn, Failure.speculate]

theorem typeOrPredicate_result {src : Read.Input} :
    Doc.eval src.entry src.bytes call ctx pos typeOrPredicate =
      if namedPredicateStart src ctx pos then
        markReply .type_or_predicate "predicate" pos (cutReply pos (call .type_predicate ctx pos))
      else markReply .type_or_predicate "type" pos (call .type ctx pos) := by
  rw [typeOrPredicate, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, predicateAhead_result]
  cases namedPredicateStart src ctx pos with
  | false => rfl
  | true =>
    cases h : call .type_predicate ctx pos with
    | fail why => cases why <;> simp [Doc.eval, h, choiceReply, markReply, cutReply]
    | hit => simp [Doc.eval, h, choiceReply, markReply, cutReply, Derivation.append]

private def returnType (text : String) : Reply Node :=
  run grammar (ascii text) 32 .type_or_predicate
    ((Context.root .tsx).enter (.functionBody .asyncGenerator)) 0

example : (match returnType "asserts is T" with
    | .hit n 12 tr =>
      n.children.map Node.kind == [.identifier, .typeReference] &&
      n.children.map (·.flags.awaitContext) == [true, false] &&
      n.children.map (·.flags.yieldContext) == [true, false] &&
      tr.marks.head? == some ⟨.type_or_predicate, "predicate", 0, 12⟩
    | _ => false) = true := by decide +kernel

example : (match returnType "await is T", returnType "x\nis T" with
    | .hit a 5 x, .hit b 1 y =>
      a.kind == .typeReference && b.kind == .typeReference &&
      x.tokens.map Token.kind == [.kwAwait] && y.tokens.map Token.kind == [.identifier]
    | _, _ => false) = true := by decide +kernel

private def resultAfter (delimiter : TokenKind) (text : String) : Reply Node :=
  let src := ascii text
  eval src (run grammar src 40) ((Context.root .ts).enter .conditionalBound) 0
    (returnAfter (r := .function_type) delimiter)

example : (match resultAfter .arrow "=> X extends Y ? T : U" with
    | .hit n 22 tr => n.kind == .conditionalType && !n.flags.disallowConditionalTypes &&
      n.span == ⟨3, 22⟩ && tr.marks.head? == some ⟨.signature_return, "arrow", 0, 22⟩
    | _ => false) = true := by decide +kernel

example : (match resultAfter .colon ": name is T", resultAfter .arrow ": name is T" with
    | .hit n 11 tr, .fail .miss => n.kind == .typePredicate &&
      n.span == ⟨2, 11⟩ && tr.marks.head? == some ⟨.signature_return, "colon", 0, 11⟩
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full
