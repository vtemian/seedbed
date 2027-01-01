import Spec.TypeScript.Full.Rules.TypeProbe

namespace Spec.TypeScript.Full

open Initial (Chain tok)

def chainProperty {r} (first : Bool) (typed : Bool := true) : Body r Access :=
  let name : Body r Node := if first then
      .map Prod.snd (.seq (.validate (fun _ t => if propertyWord t then none else some t.span.start)
        (.peek .normal)) (.cut (.ref .property_access)))
    else requiredProperty (.ref .property_access)
  let issue : Initial.Context → Nat × Node → Option Nat :=
    if typed then fun _ (p, n) => if n.kind == .privateIdentifier then some p else none
    else fun _ _ => none
  .map (fun (_, n) => .property n) (.validate issue (.seq .here name))

def plainCall {r} : Body r Access :=
  .map (fun args => .call args.items) (.ref .arguments)

def genericTag {r} : Body r Access :=
  .map (fun (types, tpl) => .genericTagged types.items tpl)
    (.seq expressionArguments (.ref .tagged_template))

def genericCall {r} (required : Bool) : Body r Access :=
  let args : Body r Delimited := if required then
      .map Prod.snd (.seq (.validate (fun _ t =>
        if t.kind == .leftParen then none else some t.span.start) (.peek .normal))
        (.cut (.ref .arguments)))
    else .ref .arguments
  .map (fun (types, values) => .genericCall types.items values.items)
    (.seq expressionArguments args)

def optionalSuffix (typed : Bool := true) : Body .optional_suffix Access :=
  .choice (.tag ⟨"call", by decide⟩ plainCall)
    (.choice (.tag ⟨"element", by decide⟩ (.map Initial.AccessAction.element (.ref .element_access)))
      (.choice (taggedSuffix ⟨"tagged", by decide⟩)
        (.choice (.tag ⟨"generic_tagged", by decide⟩ genericTag)
          (.choice (.tag ⟨"generic_call", by decide⟩ (genericCall true))
            (.tag ⟨"property", by decide⟩ (chainProperty true typed))))))

def chainStart : Body .optional_chain (Node × Suffix) :=
  .tag ⟨"start", by decide⟩ (.mapWithContext (fun ctx (t, first) =>
    (Node.inContext ctx t.span .questionDotToken .nil, first))
    (.seq (tok .questionDot) (takenSuffix (.cut (.ref .optional_suffix)))))

def chainMember (typed : Bool := true) : Body .optional_chain Access :=
  .choice (.tag ⟨"call", by decide⟩ (.choice plainCall (genericCall false)))
    (.choice (elementSuffix ⟨"element", by decide⟩)
      (.tag ⟨"property", by decide⟩ (.map Prod.snd (.seq (tok .dot) (chainProperty false typed)))))

def chainTagged : Body .optional_chain Access :=
  .tag ⟨"tagged", by decide⟩
    (.choice (.map Initial.AccessAction.tagged (.ref .tagged_template)) genericTag)

def chainContinuation (typed : Bool := true) : Body .optional_chain (List Suffix) :=
  .choice (.map List.singleton (takenSuffix chainTagged))
    (.map (fun (bangs, member) => bangs ++ [member])
      (.seq (.many (takenSuffix (nonNullSuffix ⟨"non_null", by decide⟩))) (takenSuffix (chainMember typed))))

def optionalChain (typed : Bool := true) : Body .optional_chain (Chain Node) :=
  .map (fun ((question, first), rest) => ⟨question, first, rest.flatten⟩)
    (.seq chainStart (.many (chainContinuation typed)))

def applyChain (ctx : Initial.Context) (head : Node) (chain : Chain Node) : Node :=
  let flags := { Flags.ofContext ctx with optionalChain := true }
  let first := Suffix.build flags (some chain.questionDot) head chain.first
  chain.rest.foldl (Suffix.build flags none) first

abbrev AccessGroup := Sum Suffix (Chain Node)

def applyGroup (ctx : Initial.Context) (head : Node) : AccessGroup → Node
  | .inl s => Suffix.apply ctx head s
  | .inr c => applyChain ctx head c

def accessGroup : Body .left_hand_side AccessGroup :=
  .choice (.map Sum.inl accessSuffix) (.tag ⟨"optional", by decide⟩ (.map Sum.inr (.ref .optional_chain)))

def leftHandSide : Body .left_hand_side Node :=
  .mapWithContext (fun ctx (head, xs) => xs.foldl (applyGroup ctx) head)
    (.seq leftHead (.many accessGroup))

end Spec.TypeScript.Full
