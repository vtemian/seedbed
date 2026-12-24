import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.NameEval

namespace Spec.TypeScript.Full

open Initial

def variableMissing (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok word =>
    if word.kind == .kwOf then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal with
      | .error _ => false
      | .ok id =>
        if NameRole.ordinary.accepts id.kind && ctx.permitsReference id.kind then
          match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes id.span.stop .normal with
          | .error _ => false
          | .ok close => close.kind == .rightParen
        else false
    else false

def variableFinish (kind : DeclarationKind) (missing : Bool) (_ : Source) (ctx : Context)
    (start : Nat) (items : Items Node) : Reply Node :=
  .hit (.mk ⟨start, items.span.stop⟩ .variableDeclarationList (.many items .nil)
    { Flags.ofContext ctx with declarationKind := some kind, missingDeclarations := missing })
    items.span.stop {}

def variableContents (src : Read.Input) (ctx : Context) (read : Nat → Reply Node)
    (kind : DeclarationKind) (start pos : Nat) : Reply Node :=
  if variableMissing src ctx pos then
    variableFinish kind true src ctx start (emptyArrayItems pos)
  else commaCollect src ctx (emptyArrayItems pos) read (variableFinish kind false src ctx start)

def variableWord (src : Read.Input) (ctx : Context) (read : Nat → Reply Node)
    (kind : DeclarationKind) (pos : Nat) (key : TokenKind) : Reply Node :=
  bindReply (importWord src ctx pos key) fun word q =>
    variableContents src ctx read kind word.span.start q

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {kind : DeclarationKind} {r : Rule} {extra : Rule → Bool} {read : Nat → Reply Node}

private theorem eval_variableMissing :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos
      (.look (.seq (tok .kwOf) (.seq referenceToken (tok .rightParen)))) =
      if variableMissing src ctx pos then .hit () pos {} else .fail .miss := by
  simp only [variableMissing, Doc.eval_look, Doc.eval_seq, eval_importToken (src := src) (k := .kwOf) (by decide),
    eval_importToken (src := src) (k := .rightParen) (by decide), importToken, beq_iff_eq]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok word =>
    by_cases hw : word.kind = .kwOf
    · simp only [ite_eq_left hw, bindReply]
      rw [referenceToken, Doc.eval, Doc.eval]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal with
      | error => rfl
      | ok id =>
        cases h : NameRole.ordinary.accepts id.kind
        · simp [h, lookReply, Failure.speculate]
        simp only [h, NameRole.accepts_ne_eof h, ne_eq, not_false_eq_true,
          and_self, ↓reduceIte, jsxEscape, Bool.true_and, Bool.false_and, Bool.false_eq_true,
          show (Goal.normal == Goal.jsxTag) = false by rfl]
        cases ctx.permitsReference id.kind
        · rfl
        simp only [↓reduceIte]
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes id.span.stop .normal with
        | error => rfl
        | ok close =>
          by_cases hc : close.kind = .rightParen <;>
            simp [hc, lookReply, Failure.speculate]
    · simp [hw, bindReply, lookReply, Failure.speculate]

theorem variableContents_committed : variableContents src ctx read kind start pos ≠ .fail .miss := by
  rw [variableContents]
  split
  · intro h; cases h
  rw [commaCollect]
  cases h : commaItemsTail src ctx (emptyArrayItems pos) read with
  | fail why => cases why <;> first | exact False.elim (commaItemsTail_committed h) | simp [bindReply]
  | hit => simp [bindReply, variableFinish]

theorem eval_variableList (kind : DeclarationKind) (first : Body r Token) :
    Doc.eval src.entry src.bytes call ctx pos (variableList kind first) =
      bindReply (Doc.eval src.entry src.bytes call ctx pos first) fun word q =>
        variableContents src ctx (call .variable_declaration ctx) kind word.span.start q := by
  simp only [variableList, Doc.eval_importMap, Doc.eval_seq, bindReply_assoc, bindReply_pure]
  apply congrArg (bindReply _)
  funext word q
  simp only [declarationItems, Doc.eval_choice, Doc.eval_map, Doc.eval_seq, Doc.eval_here,
    eval_variableMissing (src := src), eval_commaItemsTail (src := src) _ rfl, Doc.eval_ref, bindReply_assoc,
    bindReply_pure, variableContents]
  split
  · rfl
  simp only [bindReply, choiceReply, commaCollect]
  cases h : commaItemsTail src ctx (emptyArrayItems q) (call .variable_declaration ctx) with
  | fail => rfl
  | hit done stop =>
    have last : done.span.stop = stop := congrArg Span.stop (commaItemsTail_span h)
    subst stop
    simp [variableFinish, Derivation.append]

theorem run_incremental_using_declaration (d : Nat) (on : extra .using_declaration = true) :
    Read.run (incremental extra) src (d + 1) .using_declaration ctx pos =
      markReply .using_declaration "using" pos
        (variableWord src ctx (Read.run (incremental extra) src d .variable_declaration ctx)
          .usingResource pos .kwUsing) := by
  rw [Read.incremental_step (body := usingDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos usingDeclaration = _
  rw [usingDeclaration, Doc.eval_tag, ite_eq_left (by rfl), eval_variableList (src := src),
    eval_importWord (src := src) (by decide)]
  rfl

theorem run_incremental_await_using_declaration (d : Nat)
    (on : extra .await_using_declaration = true) :
    Read.run (incremental extra) src (d + 1) .await_using_declaration ctx pos =
      markReply .await_using_declaration "await_using" pos
        (bindReply (importWord src ctx pos .kwAwait) fun word q =>
          bindReply (importWord src ctx q .kwUsing) fun _ p =>
            variableContents src ctx (Read.run (incremental extra) src d .variable_declaration ctx)
              .awaitUsing word.span.start p) := by
  rw [Read.incremental_step (body := awaitUsingDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos awaitUsingDeclaration = _
  rw [awaitUsingDeclaration, Doc.eval_tag, ite_eq_left (by rfl), eval_variableList (src := src)]
  simp only [Doc.eval_map, Doc.eval_seq, eval_importWord (src := src) (k := .kwAwait) (by decide),
    eval_importWord (src := src) (k := .kwUsing) (by decide), bindReply_assoc, bindReply_pure]

end Spec.TypeScript.Full
