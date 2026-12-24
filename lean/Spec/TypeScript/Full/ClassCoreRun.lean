import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ClassBodyRun
import Spec.TypeScript.Full.HeritageLeadRun

namespace Spec.TypeScript.Full

open Initial

def classImplements (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t =>
    if t.kind = .kwImplements then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | .error _ => false
      | .ok next => NameRole.property.accepts next.kind
    else false

def classOptionalName (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply (Option Node) :=
  if classImplements src ctx pos then .hit none pos {}
  else optReply pos (call .binding_identifier ctx pos)

def classScope (ctx : Context) : Context :=
  ctx.enter (.classBody ctx.flags.declarationExport.isSome)

def classGate (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then .hit t pos {} else .fail (.syntaxError t.span.start)

structure ClassLead where
  expression : Bool
  mods : Option (Items Node)
  kw : Token
  cut : Nat
  name : Option Node
  params : Option Delimited

def classApply (mods : Option (Items Node)) (v : Node) : Node :=
  match mods with
  | some items => classExpressionModifiers items v
  | none => v

def ClassLead.node (lead : ClassLead) (ctx : Context) (bases : Option (Items Node))
    (body : Delimited) : Node :=
  classApply lead.mods
    (Node.classHead ctx lead.expression lead.kw lead.name lead.params bases body)

def classMembers (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (lead : ClassLead) (bases : Option (Items Node)) : Reply Node :=
  bindReply (classGate src (classScope ctx) pos) fun _ p =>
    bindReply (cutReply lead.cut (call .class_body (classScope ctx) p)) fun body q =>
      .hit (lead.node ctx bases body) q {}

def classHeritage (src : Read.Input) (ctx : Context) (call : Call Value)
    (lead : ClassLead) (start pos : Nat) (values : List Node) (fuel : Nat) : Reply Node :=
  bindReply (decoratorRest (call .heritage_clause (classScope ctx)) start pos values fuel)
    fun bases q => classMembers src ctx q call lead (optionalHeritage bases)

def classParameters (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (expression : Bool) (mods : Option (Items Node)) (kw : Token) (cut : Nat) (name : Option Node) : Reply Node :=
  bindReply (optReply pos (call .type_parameters ctx pos)) fun params p =>
    classHeritage src ctx call ⟨expression, mods, kw, cut, name, params⟩ p p [] (src.bytes.length - p + 1)

def classNamed (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (expression : Bool) (mods : Option (Items Node)) (kw : Token) : Reply Node :=
  bindReply (classOptionalName src ctx pos call) fun name p =>
    classParameters src ctx p call expression mods kw pos name

def classCoreReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (expression : Bool) (mods : Option (Items Node)) : Reply Node :=
  bindReply (importWord src ctx pos .kwClass) fun kw p =>
    classNamed src ctx p call expression mods kw

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat} {r : Rule}

private theorem eval_classNegative :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos
      (.negative (.seq (tok .kwImplements) (.name .normal .property))) =
      if classImplements src ctx pos then .fail .miss else .hit () pos {} := by
  rw [Doc.eval_negative, Doc.eval, tok, Doc.eval, classImplements]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .kwImplements
    case neg => simp [h, negativeReply]
    have hn : t.kind ≠ .eof := by rw [h]; decide
    simp only [ite_eq_left h, ite_eq_left (And.intro h hn), Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => rfl
    | ok next =>
      by_cases good : NameRole.property.accepts next.kind = true
      · have ne := NameRole.accepts_ne_eof good
        simp only [ite_eq_left good, ite_eq_left (And.intro good ne)]
        rfl
      simp [good, negativeReply]

theorem eval_opt_className :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (opt className) = classOptionalName src ctx pos call := by
  rw [Doc.eval_opt, className, Doc.eval, Doc.eval, eval_classNegative (src := src), classOptionalName]
  cases classImplements src ctx pos with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Doc.eval_ref]
    cases call .binding_identifier ctx pos <;> simp [Derivation.append]

theorem cut_className :
    cutReply start (classOptionalName src ctx pos call) = classOptionalName src ctx pos call := by
  unfold classOptionalName
  split
  · rfl
  exact import_cut_opt _

theorem eval_classGate :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (signatureDelimiter .leftBrace) = classGate src ctx pos := by
  rw [signatureDelimiter, Doc.eval, Doc.eval, classGate]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases h : t.kind = .leftBrace <;> simp [h]

theorem cut_classGate :
    cutReply start (classGate src ctx pos) = classGate src ctx pos := by
  unfold classGate
  split
  · rfl
  split <;> rfl

end Spec.TypeScript.Full
