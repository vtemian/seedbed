import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadProbe
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.ValueAccessorRun
import Spec.TypeScript.Full.ClassConstructorEval

namespace Spec.TypeScript.Full

open Initial

def Node.classConstructor (ctx : Context) (start : Nat) (types : Option Delimited)
    (args : Delimited) (ty body : Option Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .«constructor»
    (.optionalMany none (.optionalMany (types.map Delimited.items)
      (.many args.items (.optional ty (.optional body (.derived .nil))))))

def constructorTail (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (label : String) (kw : Token) : Reply Node :=
  markReply .constructor_declaration label pos
    (prependReply {tokens := [kw]} (functionTypes src ctx kw.span.stop d call .ordinary
      kw.span.stop false (fun ts ps ty => .declaration
        (Node.classConstructor ctx kw.span.start ts ps ty))))

def quotedName (src : Source) (start : Nat) : Option Bool :=
  match stringLiteral src start with
  | .ok (some literal) => some (literal.value == ascii "constructor")
  | _ => none

def quotedHead (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kw : Token) : Reply Node :=
  match quotedName src.bytes kw.span.start with
  | none => .fail .miss
  | some same =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
    | .error e => .fail (.lexical e)
    | .ok next =>
      if same && next.kind == .leftParen then constructorTail src ctx pos d call "quoted" kw
      else .fail .miss

def classConstructorReply (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwConstructor then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else constructorTail src ctx pos d call "keyword" kw
    else if kw.kind = .stringLiteral then quotedHead src ctx pos d call kw else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool} {kw : Token}

private theorem scannedString (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw) :
    (stringAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos)).map
        (fun xs => xs == ascii "constructor") =
      quotedName src.bytes kw.span.start := by
  obtain ⟨raw, he, same⟩ := Read.scan_probed (src := src) (goal := .normal)
    (mode := ctx.mode) (by decide) hs
  rw [← same]
  unfold Read.probe Initial.scan at he
  split at he
  · contradiction
  split at he
  · contradiction
  next items start leading =>
    split at he
    · contradiction
    cases he
    simp only [stringAhead, leading, quotedName]
    cases stringLiteral src.bytes start with
    | error => rfl
    | ok x => cases x <;> rfl

private theorem evalClassConstructorPart (label : Alternative .constructor_declaration)
    (head : Body .constructor_declaration Token)
    (enabled' : enabled .constructor_declaration label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (constructorDeclarationPart label head) =
      let call := Read.run (incremental extra) src d
      markReply .constructor_declaration label.val pos
        (bindReply (Doc.eval src.entry src.bytes call ctx pos head) fun t p => functionTypes src ctx p d call .ordinary p false
          (fun ts ps ty => .declaration (Node.classConstructor ctx t.span.start ts ps ty))) := by
  simp only [constructorDeclarationPart, Doc.eval_tag, ite_eq_left enabled', Doc.eval_importMap,
    Doc.eval_seq, Doc.eval_cut, bindReply_assoc, bindReply_pure]
  congr 2
  funext t p
  exact eval_anchoredSignature (src := src) .ordinary (Node.classConstructor ctx t.span.start)

private theorem quotedPart (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (constructorDeclarationPart ⟨"quoted", by decide⟩ quotedConstructor) =
      if kw.kind = .stringLiteral then quotedHead src ctx pos d (Read.run (incremental extra) src d) kw
      else .fail .miss := by
  rw [evalClassConstructorPart (src := src) _ _ rfl, quotedHead, ← scannedString (src := src) hs, quotedConstructor]
  simp only [Doc.eval, tok]
  cases stringAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes pos) with
  | none => by_cases h : kw.kind = .stringLiteral <;> simp only [h, ↓reduceIte] <;> rfl
  | some units =>
    by_cases h : kw.kind = .stringLiteral
    case neg => simp [hs, h, bindReply, markReply]
    have ne : kw.kind ≠ .eof := by rw [h]; decide
    simp only [hs, ite_eq_left h, ite_eq_left (And.intro h ne), Option.map_some]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
    | error => rfl
    | ok next =>
      cases hguard : (units == ascii "constructor" && next.kind == .leftParen) <;>
        simp only [hguard, Bool.false_eq_true, ↓reduceIte, import_bind_hit, constructorTail] <;> rfl

private theorem noAlternative (answer : Reply Node) : choiceReply answer (.fail .miss) = answer := by
  cases answer with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem run_incremental_constructor_declaration (d : Nat)
    (on : extra .constructor_declaration = true) :
    Read.run (incremental extra) src (d + 1) .constructor_declaration ctx pos =
      classConstructorReply src ctx pos d (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := constructorDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos constructorDeclaration = _
  rw [constructorDeclaration, Doc.eval_choice, evalClassConstructorPart (src := src) _ _ rfl, classConstructorReply]
  dsimp only
  rw [Read.eval_typeKeyword (src := src) _ (by decide)]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    rw [quotedPart (src := src) hs]
    by_cases hk : t.kind = .kwConstructor
    case neg => simp only [ite_eq_right hk]; rfl
    have ne : t.kind ≠ .stringLiteral := by rw [hk]; decide
    simp only [ite_eq_left hk, ite_eq_right ne, noAlternative]
    cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;>
      simp only [↓reduceIte, Bool.false_eq_true, import_bind_hit] <;> rfl

end Spec.TypeScript.Full
