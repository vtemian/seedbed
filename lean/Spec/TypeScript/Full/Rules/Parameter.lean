import Spec.TypeScript.Full.Rules.Modifier
import Spec.TypeScript.Full.Rules.Object
import Spec.TypeScript.Full.Rules.TypeAtoms

namespace Spec.TypeScript.Full

open Initial (opt tok)

def annotationTarget : Body .annotation Node :=
  .choice (missingTypeAt typeOperandEnd) (.ref .type)

def annotation : Body .annotation Node :=
  .tag ⟨"colon", by decide⟩ (.map Prod.snd (.seq (tok .colon) (.cut annotationTarget)))

def Node.thisParameter (ctx : Initial.Context) (t : Token) (ty : Option Node) (stop : Nat) : Node :=
  let name := Node.inContext ctx t.span .identifier (.derived .nil)
  Node.inContext ctx ⟨t.span.start, stop⟩ .parameter
    (.optionalMany none (.optional none (.optional (some name)
      (.optional none (.optional ty (.optional none .nil))))))

def thisParameter : Body .this_parameter Node :=
  .tag ⟨"this", by decide⟩ (.mapWithContext (fun ctx (t, ty, stop) => Node.thisParameter ctx t ty stop)
    (.seq (tok .kwThis) (.seq (opt (.ref .annotation)) .here)))

def restParameter : Body .rest_parameter Node :=
  .tag ⟨"dots", by decide⟩ (tokenNode .ellipsis .dotDotDotToken .nil)

def missingParameterName : Body .parameter Node :=
  .mapWithContext (fun ctx p => Node.inContext ctx ⟨p, p⟩ .identifier (.derived .nil))
    (.guard (fun ctx _ => ctx.flags.typeProbe) .here)

def parameterName : Body .parameter Node :=
  let probe : Body .parameter Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  .choice (.ref .binding_name) (.map Prod.snd (.seq probe (.ref .private_name)))

def requiredBindingName : Body .parameter Node :=
  let lead : Body .parameter Token := .validate (fun ctx t =>
    if ctx.flags.typeProbe || Initial.NameRole.ordinary.accepts t.kind ||
        t.kind == .leftBracket || t.kind == .leftBrace || t.kind == .eof
      then none else some t.span.start) (.peek .normal)
  .map Prod.snd (.seq lead (.choice parameterName missingParameterName))

def parameterHead : Body .parameter (Option Node × Node) :=
  .choice (.map (fun (dots, name) => (some dots, name))
      (.seq (.ref .rest_parameter) (.cut requiredBindingName)))
    (.map (fun name => (none, name)) parameterName)

def parameterQuestion : Body .parameter Node :=
  .tag ⟨"optional", by decide⟩ (tokenNode .question .questionToken .nil)

def parameterType : Body .parameter Node :=
  .tag ⟨"annotation", by decide⟩ (.ref .annotation)

def parameterDefaultValue : Body .parameter Node :=
  .tag ⟨"default", by decide⟩ (.ref .initializer)

def Node.parameter (ctx : Initial.Context) (dots : Option Node) (name : Node)
    (question ty init : Option Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨(dots.getD name).span.start, stop⟩ .parameter
    (.optionalMany none (.optional dots (.optional (some name)
      (.optional question (.optional ty (.optional init .nil))))))

def bindingParameter : Body .parameter Node :=
  .mapWithContext (fun ctx ((dots, name), question, ty, init, stop) =>
    Node.parameter ctx dots name question ty init stop)
    (.seq (.tag ⟨"binding", by decide⟩ parameterHead)
      (.seq (opt parameterQuestion) (.seq (opt parameterType) (.seq (opt parameterDefaultValue) .here))))

def parameterBody : Body .parameter Node :=
  .choice (.tag ⟨"this", by decide⟩ (.ref .this_parameter)) (.within .parameterBinding bindingParameter)

def formalModifiers : Body .parameter (Initial.Items Node × Token) :=
  .tag ⟨"modifiers", by decide⟩ (.validate (fun ctx (mods, t) =>
    if ctx.flags.typeProbe || Initial.NameRole.ordinary.accepts t.kind ||
        t.kind == .leftBracket || t.kind == .leftBrace || t.kind == .kwThis ||
        t.kind == .ellipsis
      then none else some (if t.kind == .eof then mods.span.stop else t.span.start))
    (.seq (.within .parameterModifiers modifierGroups) (.peek .normal)))

def applyParameterModifiers (mods : Initial.Items Node) : Node → Node
  | .mk span .parameter (.optionalMany _ fs) flags =>
    let start := (mods.values.head?.map (·.span.start)).getD span.start
    .mk ⟨start, span.stop⟩ .parameter (.optionalMany (some mods) fs) flags
  | n => n

def modifierIssue (ctx : Initial.Context) (parts : Option (Initial.Items Node × Token) × Node) :
    Option Nat :=
  match parts.1 with
  | some (mods, t) => if !ctx.flags.typeProbe && t.kind == .kwThis then some mods.span.start else none
  | none => none

def parameter : Body .parameter Node :=
  .map (fun (front, n) => match front with
    | none => n
    | some (mods, _) => applyParameterModifiers mods n)
    (.validate modifierIssue (.seq (opt formalModifiers) parameterBody))

def stalledParameterKinds : List TokenKind :=
  [.kwVoid, .kwNull, .kwTypeof, .kwNew, .kwTrue, .kwFalse, .kwImport,
   .bar, .ampersand, .stringLiteral, .numericLiteral, .bigIntLiteral, .star,
   .bang, .noSubstitutionTemplateLiteral, .templateHead]

def stalledParameter : Body .parameter_list Token :=
  stalledParameterKinds.foldr (fun kind rest => .choice (tok kind) rest) (tok .less)

def missingParameterPrefix : Body .parameter_list Unit :=
  let reserved : Body .parameter_list Token :=
    .choice (tok .kwConst) (.choice (tok .kwDefault) (.choice (tok .kwExport) (tok .kwIn)))
  .choice (.map (fun _ => ()) (.within .parameterModifiers modifierGroups))
    (.map (fun _ => ()) reserved)

def namelessParameterHead : Body .parameter_list Unit :=
  .choice (.map (fun _ => ()) (tok .question))
    (.map (fun _ => ()) (.seq missingParameterPrefix (opt (tok .question))))

def namelessParameter : Body .parameter_list (Option Node × Option Token) :=
  .map (fun (_, _, _, comma) => (none, comma))
    (.seq namelessParameterHead (.seq (opt (.ref .annotation))
      (.seq (opt (.ref .initializer)) (opt (tok .comma)))))

def probeParameterStep : Body .parameter_list (Option Node × Option Token) :=
  .choice (.map (fun (n, comma) => (some n, comma)) (.seq (.ref .parameter) (opt (tok .comma))))
    (.choice namelessParameter (.map (fun _ => (none, none)) stalledParameter))

def probeParameterList : Body .parameter_list Delimited :=
  let probe : Body .parameter_list Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  let items : Body .parameter_list (Initial.Items Node) :=
    .map (fun (p, entries, q) =>
      ⟨⟨p, q⟩, entries.filterMap Prod.fst, (entries.getLast?.bind Prod.snd).isSome⟩)
      (.seq .here (.seq (.many probeParameterStep) .here))
  .map (fun (_, e) => ⟨e.span, e.value⟩) (.seq probe
    (.delimited (tok .leftParen) items (typeClose .rightParen (requiredRight .rightParen))))

def parameterList : Body .parameter_list Delimited :=
  .tag ⟨"parameters", by decide⟩ (.choice probeParameterList (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (tok .leftParen) (.commaItems (.ref .parameter) true true) (requiredRight .rightParen))))

end Spec.TypeScript.Full
