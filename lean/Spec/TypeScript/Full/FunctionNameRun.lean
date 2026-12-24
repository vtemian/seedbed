import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.FunctionSignatureRun

namespace Spec.TypeScript.Full

open Initial

structure FunctionLead where
  start : Nat
  modifiers : Option (Items Node)
  star : Option Node
  kind : FunctionKind
  expression : Bool

def FunctionLead.inner (lead : FunctionLead) (ctx : Context) : Context :=
  if lead.expression then ctx.enter .expression else ctx

def FunctionLead.nameContext (lead : FunctionLead) (ctx : Context) : Context :=
  if lead.expression then (ctx.enter .expression).enter (.functionName lead.kind) else ctx

def FunctionLead.exported (lead : FunctionLead) (ctx : Context) : Bool :=
  !lead.expression && ctx.flags.declarationExport.isSome

def FunctionLead.build (lead : FunctionLead) (ctx : Context) (name : Option Node) : FunctionBuilder :=
  fun types args result =>
    if lead.expression then
      .expression fun body => Node.inContext ctx ⟨lead.start, body.span.stop⟩ .functionExpression
        (.optionalMany lead.modifiers (.optional lead.star (.optional name
          (.optionalMany (types.map Delimited.items) (.many args.items
            (.optional result (.child body (.derived .nil))))))))
    else
      .declaration fun body stop => Node.inContext ctx ⟨lead.start, stop⟩ .functionDeclaration
        (.optionalMany none (.optional lead.star (.optional name
          (.optionalMany (types.map Delimited.items) (.many args.items
            (.optional result (.optional body (.optionalMany none .nil))))))))

def functionNameCheck (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Reply (Option Node)) : Reply (Option Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if ctx.flags.declarationExport == some true || NameRole.ordinary.accepts t.kind
    then read else .fail (.syntaxError t.span.start)

def functionNameReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (lead : FunctionLead) : Reply (Option Node) :=
  let read := optReply pos (call .binding_identifier (lead.nameContext ctx) pos)
  if lead.expression then read else functionNameCheck src ctx pos read

def functionTailReply (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (lead : FunctionLead) : Reply Node :=
  bindReply (functionNameReply src ctx pos call lead) fun name p =>
    functionTypes src (lead.inner ctx) p d call lead.kind pos (lead.exported ctx) (lead.build ctx name)

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {kind : FunctionKind} {extra : Rule → Bool}

theorem eval_declaredFunctionName :
    Doc.eval src.entry src.bytes call ctx pos declaredFunctionName =
      functionNameCheck src ctx pos (optReply pos (call .binding_identifier ctx pos)) := by
  rw [declaredFunctionName, Doc.eval, Doc.eval, Doc.eval, Doc.eval, functionNameCheck]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : (ctx.flags.declarationExport == some true || NameRole.ordinary.accepts t.kind) = true
    · simp only [ite_eq_left h, Doc.eval_opt, Doc.eval_ref]
      cases optReply pos (call .binding_identifier ctx pos) <;> simp [Derivation.append]
    simp [h]

theorem cut_declaredFunctionName {start : Nat} :
    cutReply start (functionNameCheck src ctx pos (optReply pos (call .binding_identifier ctx pos))) =
      functionNameCheck src ctx pos (optReply pos (call .binding_identifier ctx pos)) := by
  rw [functionNameCheck]
  split
  · rfl
  split
  · exact import_cut_opt _
  rfl

theorem eval_functionDeclarationTail (kw : Token) (star : Option Node) :
    bindReply (cutReply pos (Doc.eval (owner := .function_declaration) src.entry src.bytes
      (Read.run (incremental extra) src d) ctx pos
      (.seq declaredFunctionName (.seq (opt (.ref .type_parameters)) (declarationSignature kind)))))
      (fun v q => .hit (Node.declaredFunction ctx kw star v.1 v.2.1
        v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) q {}) =
    functionTailReply src ctx pos d (Read.run (incremental extra) src d)
      ⟨kw.span.start, none, star, kind, false⟩ := by
  simp only [Doc.eval_seq, eval_declaredFunctionName (src := src), Doc.eval_opt, Doc.eval_ref, import_cut_bind,
    import_cut_opt, cut_declaredFunctionName, import_cut_hit, bindReply_assoc, bindReply_pure,
    functionTailReply, functionNameReply, FunctionLead.nameContext, FunctionLead.inner,
    FunctionLead.exported, functionTypes, Bool.false_eq_true, Bool.not_false, Bool.true_and,
    ↓reduceIte]
  congr 1
  funext name p
  congr 1
  funext types q
  exact eval_declarationParams (src := src) (Node.declaredFunction ctx kw star name types)

def expressionFunctionNode (ctx : Context) (start : Nat) (mods : Option (Items Node))
    (star name : Option Node) (types : Option Delimited) (args : Delimited)
    (ty : Option Node) (body : Node) : Node :=
  Node.inContext ctx ⟨start, body.span.stop⟩ .functionExpression
    (.optionalMany mods (.optional star (.optional name (.optionalMany (types.map Delimited.items)
      (.many args.items (.optional ty (.child body (.derived .nil))))))))

theorem eval_functionExpressionTail (start : Nat) (mods : Option (Items Node))
    (star : Option Node) :
    bindReply (cutReply pos (Doc.eval src.entry src.bytes call (ctx.enter .expression) pos
        (functionExpressionTail kind)))
      (fun v q => .hit (expressionFunctionNode ctx start mods star v.1 v.2.1
        v.2.2.1 v.2.2.2.1 v.2.2.2.2) q {}) =
    functionTailReply src ctx pos d call ⟨start, mods, star, kind, true⟩ := by
  simp only [functionExpressionTail, Doc.eval_seq, eval_functionParameters (src := src), eval_functionRequired (src := src),
    Doc.eval_within, Doc.eval_opt, returnAfter_result, accessorReturn, Doc.eval_ref, import_cut_bind,
    import_cut_opt, import_cut_hit, bindReply_assoc, bindReply_pure, functionTailReply,
    functionNameReply, FunctionLead.nameContext, FunctionLead.inner, FunctionLead.exported,
    FunctionLead.build, functionTypes, functionParams, functionReturn, functionFinish,
    expressionFunctionNode, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

end Spec.TypeScript.Full
