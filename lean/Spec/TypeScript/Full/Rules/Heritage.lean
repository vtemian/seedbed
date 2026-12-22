import Spec.TypeScript.Full.Rules.New
import Spec.TypeScript.Full.Rules.TypeAtoms
import Spec.TypeScript.Full.Rules.Yield

namespace Spec.TypeScript.Full

open Initial (Items tok)

def heritageStart : Body .heritage_element Unit :=
  let ordinary : Body .heritage_element Token := .guard (fun ctx t =>
    t.kind != .leftBrace && t.kind != .kwImplements && t.kind != .privateIdentifier &&
      t.kind != .at && (t.kind == .kwImport || primaryLead ctx t.kind)) (.peek .normal)
  let afterEmpty : Body .heritage_element Token := .guard (fun _ t =>
    t.kind != .comma && t.kind != .leftBrace && t.kind != .kwExtends && t.kind != .kwImplements)
    (.peek .normal)
  let object : Body .heritage_element Unit :=
    .look (.seq (tok .leftBrace) (.negative (.seq (tok .rightBrace) afterEmpty)))
  let name : Body .heritage_element Unit :=
    .look (.seq (tok .kwImplements) (.negative expressionStart))
  .choice (.map (fun _ => ()) ordinary) (.choice object name)

def Node.heritageBase (ctx : Initial.Context) (head : Node) (args : Option Delimited)
    (stop : Nat) : Node :=
  if head.kind = .expressionWithTypeArguments then head
  else Node.inContext ctx ⟨head.span.start, stop⟩ .expressionWithTypeArguments
    (.child head (.optionalMany (args.map Delimited.items) .nil))

theorem Node.heritageBase_instantiation (ctx : Initial.Context) (head : Node)
    (args : Option Delimited) (stop : Nat) (h : head.kind = .expressionWithTypeArguments) :
    head.heritageBase ctx args stop = head := by
  rw [Node.heritageBase, ite_eq_left h]

def heritageElement : Body .heritage_element Node :=
  let fallback : Body .heritage_element Delimited :=
    .map Prod.snd (.seq (nextKind .less) (.ref .type_arguments))
  let base : Body .heritage_element (Node × Option Delimited) :=
    .suffix (fun _ n => n.kind != .expressionWithTypeArguments) (.ref .left_hand_side) fallback
  .tag ⟨"base", by decide⟩ (.mapWithContext (fun ctx (_, (head, args), stop) =>
    head.heritageBase ctx args stop) (.seq heritageStart (.seq base .here)))

def heritagePart (label : Alternative .heritage_clause) (keyword : TokenKind)
    (allowed : keyword ∈ [TokenKind.kwExtends, .kwImplements]) : Body .heritage_clause Node :=
  .tag label (.mapWithContext (fun ctx (t, types) =>
    Node.inContext ctx ⟨t.span.start, types.span.stop⟩ .heritageClause
      (.token keyword allowed (.many types .nil)))
    (.seq (typeKeyword keyword) (.commaItems (.ref .heritage_element) true true)))

def heritageClause : Body .heritage_clause Node :=
  .choice (heritagePart ⟨"extends", by decide⟩ .kwExtends (by decide))
    (heritagePart ⟨"implements", by decide⟩ .kwImplements (by decide))

def heritageClauses {r} : Body r (Option (Items Node)) :=
  .map (fun (start, clauses, stop) =>
    if clauses.isEmpty then none else some ⟨⟨start, stop⟩, clauses, false⟩)
    (.seq .here (.seq (.many (.ref .heritage_clause)) .here))

end Spec.TypeScript.Full
