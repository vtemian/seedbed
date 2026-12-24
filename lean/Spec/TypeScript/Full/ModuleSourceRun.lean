import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadSigned
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StaticImportRun
import Spec.TypeScript.Full.ModuleAttributesEval
import Spec.TypeScript.Full.NamespaceWordEval
import Spec.TypeScript.Full.ExternalReferenceRun

namespace Spec.TypeScript.Full

open Initial

inductive SourceOwner where
  | importing (clause : Option Node)
  | exporting (typed : Bool) (clause : Option Node)

def SourceOwner.exported : SourceOwner → Bool
  | .importing _ => false
  | .exporting .. => true

def SourceOwner.build (ctx : Context) (start : Nat) (owner : SourceOwner)
    (source : Node) (attrs : Option Node) (stop : Nat) : Node :=
  match owner with
  | .importing clause =>
    Node.inContext ctx ⟨start, stop⟩ .importDeclaration
      (.optionalMany none (.optional clause (.child source (.derived (.optional attrs .nil)))))
  | .exporting typed clause =>
    Node.reExport ctx ⟨start, stop⟩ typed clause (some ⟨source, attrs⟩)

def moduleLocal (src : Read.Input) (ctx : Context) (start pos d : Nat) (owner : SourceOwner) : Reply Node :=
  match owner with
  | .importing _ => .fail .miss
  | .exporting typed clause =>
    moduleFinish src (ctx.enter .exportBody) pos d
      (fun stop => Node.reExport ctx ⟨start, stop⟩ typed clause none)

def sourceAttributes (src : Read.Input) (ctx : Context) (start pos d : Nat) (owner : SourceOwner)
    (source : Node) (answer : Reply Node) : Reply Node :=
  bindReply (optReply pos answer) fun attrs p =>
    moduleFinish src (moduleScope ctx owner.exported) p d
      (SourceOwner.build ctx start owner source attrs)

def sourceAllowsAttributes (exported : Bool) (t : Token) : Bool :=
  !t.precedingLineBreak || (!exported && t.kind == .kwWith)

def sourceAttached (src : Read.Input) (ctx : Context) (start pos d : Nat) (owner : SourceOwner)
    (source : Node) (call : Call Value) : Reply Node :=
  let c := moduleScope ctx owner.exported
  match Doc.Reader.scan ⟨c.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => sourceAttributes src ctx start pos d owner source
    (if sourceAllowsAttributes owner.exported t then call .module_attributes c pos else .fail .miss)

def sourceOperand (src : Read.Input) (ctx : Context) (start pos d : Nat) (owner : SourceOwner)
    (call : Call Value) : Reply Node :=
  let c := moduleScope ctx owner.exported
  bindReply (recoverExpression src c pos (call .module_specifier c pos)) fun source q =>
    sourceAttached src ctx start q d owner source call

def sourceFrom (src : Read.Input) (ctx : Context) (start pos d : Nat) (owner : SourceOwner)
    (required : Bool) (call : Call Value) : Reply Node :=
  let c := moduleScope ctx owner.exported
  match Doc.Reader.scan ⟨c.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwFrom then
      if !c.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else prependReply {tokens := [t]} (sourceOperand src ctx start t.span.stop d owner call)
    else if required then .fail (.syntaxError t.span.start)
    else moduleLocal src ctx start pos d owner

variable {src : Read.Input} {ctx : Context} {pos start d : Nat} {owner : SourceOwner}
  {call : Call Value} {r : Rule} {source : Node}

theorem sourceAttributes_committed (a : Reply Node) :
    sourceAttributes src ctx start pos d owner source a ≠ .fail .miss := by
  rw [sourceAttributes]
  cases h : optReply pos a with
  | fail why =>
    cases why <;> try simp [bindReply]
    cases a with
    | fail why => cases why <;> simp [optReply] at h
    | hit => contradiction
  | hit attrs q tr =>
    rw [import_bind_hit]
    cases hs : moduleFinish src (moduleScope ctx owner.exported) q d
        (SourceOwner.build ctx start owner source attrs) with
    | fail why => cases why <;> first | exact False.elim (moduleFinish_committed hs) | simp [prependReply]
    | hit => simp [prependReply]

theorem sourceAttached_committed :
    sourceAttached src ctx start pos d owner source call ≠ .fail .miss := by
  simp only [sourceAttached]
  split
  · simp
  · exact sourceAttributes_committed _

theorem sourceOperand_committed :
    sourceOperand src ctx start pos d owner call ≠ .fail .miss := by
  rw [sourceOperand]
  cases ha : recoverExpression src (moduleScope ctx owner.exported) pos
      (call .module_specifier (moduleScope ctx owner.exported) pos) with
  | fail why => cases why <;> first | exact False.elim (recover_committed _ ha) | simp [bindReply]
  | hit v q tr =>
    rw [import_bind_hit]
    cases hs : sourceAttached src ctx start q d owner v call with
    | fail why => cases why <;> first | exact False.elim (sourceAttached_committed hs) | simp [prependReply]
    | hit => simp [prependReply]

theorem sourceFrom_committed {required : Bool} (can : required = true ∨ owner.exported = true) :
    sourceFrom src ctx start pos d owner required call ≠ .fail .miss := by
  simp only [sourceFrom]
  cases Doc.Reader.scan ⟨(moduleScope ctx owner.exported).mode, src.entry⟩ src.bytes pos .normal with
  | error => simp
  | ok t =>
    simp only
    by_cases good : t.kind = .kwFrom
    · rw [ite_eq_left good]
      split
      · simp
      · cases h : sourceOperand src ctx start t.span.stop d owner call with
        | fail why =>
          cases why <;> first | exact False.elim (sourceOperand_committed h) | simp [prependReply]
        | hit => simp [prependReply]
    · rw [ite_eq_right good]
      by_cases needed : required = true
      · simp [needed]
      rw [ite_eq_right needed]
      have he := can.resolve_left needed
      cases owner with
      | importing => contradiction
      | exporting => exact moduleFinish_committed

theorem eval_sourceAttached (owner : SourceOwner) (v : Node) :
    bindReply (Doc.eval (owner := r) src.entry src.bytes call (moduleScope ctx owner.exported) pos
        (opt (attachedAttributes (!owner.exported))))
      (fun attrs p => moduleFinish src (moduleScope ctx owner.exported) p d
        (SourceOwner.build ctx start owner v attrs)) =
      sourceAttached src ctx start pos d owner v call := by
  rw [Doc.eval_opt, sourceAttached]
  cases hs : Doc.Reader.scan ⟨(moduleScope ctx owner.exported).mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [attachedAttributes, Doc.eval, hs, optReply, bindReply]
  | ok t =>
    rw [attachedAttributes_result _ hs]
    rfl

def fromToken (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwFrom then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else .hit t t.span.stop {tokens := [t]}
    else .fail (.syntaxError t.span.start)

theorem eval_moduleFrom :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos moduleFrom =
      bindReply (fromToken src ctx pos) fun _ p =>
        recoverExpression src ctx p (call .module_specifier ctx p) := by
  simp only [moduleFrom, Doc.eval_map, Doc.eval_seq, Read.eval_moduleKeyword (src := src) .kwFrom (by decide), Doc.eval_cut,
    bindReply_assoc, bindReply_pure, fromToken]
  apply congrArg (bindReply _)
  funext _ p
  rw [eval_recoverSpecifier (src := src), cut_recovered]
  cases recoverExpression src ctx p (call .module_specifier ctx p) <;>
    simp [bindReply, Derivation.append]

theorem sourceFrom_required :
    bindReply (fromToken src (moduleScope ctx owner.exported) pos) (fun _ q =>
      sourceOperand src ctx start q d owner call) =
      sourceFrom src ctx start pos d owner true call := by
  rw [fromToken, sourceFrom]
  cases Doc.Reader.scan ⟨(moduleScope ctx owner.exported).mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [↓reduceIte]
    split
    · split
      · rfl
      · exact import_bind_hit _ _ _ _
    · rfl

end Spec.TypeScript.Full
