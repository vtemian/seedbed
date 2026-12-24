import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.StatementStartRun
import Spec.TypeScript.Full.ModifierGroupHit

namespace Spec.TypeScript.Full

open Initial

structure DeclarationStyle where
  exported : Option Bool
  isAsync : Bool
  ambient : Bool

def declarationStyle (mods : Items Node) : DeclarationStyle :=
  ⟨exportModifier mods, mods.values.any (fun n => n.kind == .asyncKeyword),
    mods.values.any (fun n => n.kind == .declareKeyword)⟩

def DeclarationStyle.scope (style : DeclarationStyle) (ctx : Context) : Context :=
  if style.ambient then ctx.enter .ambient else ctx

inductive DeclarationPart where
  | fnDecl | classDecl | alias | interfaceDecl | enumDecl | moduleDecl | equals
  | imports | defaultValue | assignment | namespaceExport | exports | variableDecl

namespace DeclarationPart

def scope (style : DeclarationStyle) (ctx : Context) : DeclarationPart → Context
  | .fnDecl => ctx.enter (.declarationHead style.exported style.isAsync)
  | .classDecl => ctx.enter (.declarationHead style.exported false)
  | _ => ctx

def read (call : Call Value) (ctx : Context) (pos : Nat) : DeclarationPart → Reply Node
  | .fnDecl => call .function_declaration ctx pos
  | .classDecl => call .class_declaration ctx pos
  | .alias => call .type_alias_declaration ctx pos
  | .interfaceDecl => call .interface_declaration ctx pos
  | .enumDecl => call .enum_declaration ctx pos
  | .moduleDecl => call .module_declaration ctx pos
  | .equals => call .import_equals_declaration ctx pos
  | .imports => call .import_declaration ctx pos
  | .defaultValue => call .export_default ctx pos
  | .assignment => call .export_assignment ctx pos
  | .namespaceExport => call .namespace_export_declaration ctx pos
  | .exports => call .export_declaration ctx pos
  | .variableDecl => call .variable_statement ctx pos

def steps (call : Call Value) (ctx : Context) (pos : Nat) (style : DeclarationStyle) :
    List DeclarationPart → Reply Node
  | [] => .fail .miss
  | p :: ps => choiceReply (p.read call (p.scope style ctx) pos) (steps call ctx pos style ps)

def common : List DeclarationPart :=
  [.alias, .interfaceDecl, .enumDecl, .moduleDecl, .equals, .imports, .defaultValue,
   .assignment, .namespaceExport, .exports, .variableDecl]

def route (k : TokenKind) : List DeclarationPart :=
  if k = .kwFunction then .fnDecl :: common
  else if k = .kwClass then .classDecl :: common
  else common

end DeclarationPart

def declarationWork (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat)
    (style : DeclarationStyle) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => DeclarationPart.steps call ctx pos style (DeclarationPart.route t.kind)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}

private theorem guarded_decl (k : TokenKind) (scope : Scope) (entry : Body r Node) :
    Doc.eval src.entry src.bytes call ctx pos (.map Prod.snd (.seq (nextKind k) (.within scope entry))) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = k then Doc.eval src.entry src.bytes call (ctx.enter scope) pos entry else .fail .miss := by
  rw [Doc.eval_map, Doc.eval_seq, nextKind, Doc.eval, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = k
    · simp only [beq_iff_eq, h, ↓reduceIte, bindReply_pure, Doc.eval_within]
      cases Doc.eval src.entry src.bytes call (ctx.enter scope) pos entry <;> simp [bindReply, Derivation.append]
    · simp [h, bindReply]

private theorem decl_assoc (a b c : Reply Node) :
    choiceReply (choiceReply a b) c = choiceReply a (choiceReply b c) := by
  cases a with
  | fail why => cases why <;> rfl
  | hit => rfl

private theorem decl_last (a : Reply Node) : choiceReply a (.fail .miss) = a := by
  cases a with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem eval_declarationWorker (style : DeclarationStyle) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (declarationWorker style.exported style.isAsync) =
      declarationWork src call ctx pos style := by
  simp only [declarationWorker, Doc.eval_choice, guarded_decl, Doc.eval_ref, decl_assoc, declarationWork]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [DeclarationPart.route]
    by_cases fn : t.kind = .kwFunction
    · simp only [fn, reduceCtorEq, ↓reduceIte, DeclarationPart.common, DeclarationPart.steps,
        DeclarationPart.read, DeclarationPart.scope, decl_last]
      rfl
    by_cases cls : t.kind = .kwClass <;>
      simp only [ite_eq_right fn, cls, reduceCtorEq, ↓reduceIte, DeclarationPart.common,
        DeclarationPart.steps, DeclarationPart.read, DeclarationPart.scope, decl_last] <;> rfl

end Spec.TypeScript.Full
