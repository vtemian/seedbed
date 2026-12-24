import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.MethodCandidateRun

namespace Spec.TypeScript.Full

open Initial

def methodSelected (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start : Nat) (mods : Option (Items Node)) (p : Nat) (first : Derivation) : Reply Node :=
  let a := methodAsync ctx mods
  match importToken src ctx p .star with
  | .fail _ =>
    markReply .method_declaration (functionLabel a false) pos (prependReply first
      (methodRead src ctx p d call (functionKind a false) start mods none))
  | .hit star q tr =>
    markReply .method_declaration (functionLabel a true) pos (prependReply (first.append tr)
      (methodRead src ctx q d call (functionKind a true) start mods
        (some (Node.inContext ctx star.span .asteriskToken .nil))))

def methodReply (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match memberMods src ctx pos d extra with
    | .fail why => .fail why
    | .hit mods p tr =>
      methodSelected src ctx pos d (Read.run (incremental extra) src d) t.span.start mods p tr

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {kind : FunctionKind} {extra : Rule → Bool}

private theorem chooseLast (reply : Reply Node) : choiceReply reply (.fail .miss) = reply := by
  cases reply with
  | fail why => cases why <;> rfl
  | hit => rfl

private theorem skippedKey {p : Nat} {e : Diagnostic} (on : extra .property_name = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .error e) :
    Read.run (incremental extra) src d .property_name ctx p =
      .fail (if d = 0 then .exhausted else .lexical e) := by
  cases d with
  | zero => rfl
  | succ d => rw [run_incremental_property_name _ on, propertyNameReply, hs]; rfl

private theorem chooseGenerator (on : extra .property_name = true) (start p : Nat)
    (mods : Option (Items Node)) (first : Derivation) (a : Bool)
    (chosen : methodAsync ctx mods = a) :
    choiceReply (markReply .method_declaration (functionLabel a false) pos (prependReply first
        (methodTry src ctx p d (Read.run (incremental extra) src d) (functionKind a false) start mods)))
      (markReply .method_declaration (functionLabel a true) pos (prependReply first
        (methodTry src ctx p d (Read.run (incremental extra) src d) (functionKind a true) start mods))) =
    methodSelected src ctx pos d (Read.run (incremental extra) src d) start mods p first := by
  simp only [methodSelected, chosen, methodTry, functionStarReply, functionKind_generator,
    Bool.false_eq_true, ↓reduceIte, importToken]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
  | error e =>
    simp only [negativeReply, bindReply_pure, methodRead, functionKind_generator,
      Bool.false_eq_true, ↓reduceIte, skippedKey (d := d) on hs]
    split <;> rfl
  | ok t =>
    by_cases h : t.kind = .star
    · simp only [ite_eq_left h, negativeReply, import_bind_hit]
      simp [bindReply, prependReply, choiceReply, markReply, Derivation.append]
      cases methodRead src ctx t.span.stop d (Read.run (incremental extra) src d) (functionKind a true)
        start mods (some (Node.inContext ctx t.span .asteriskToken .nil)) <;> simp
    simp only [ite_eq_right h, negativeReply, bindReply_pure]
    exact chooseLast _

theorem run_incremental_method_declaration (d : Nat) (on : extra .method_declaration = true)
    (names : extra .property_name = true) :
    Read.run (incremental extra) src (d + 1) .method_declaration ctx pos =
      methodReply src ctx pos d extra := by
  rw [Read.incremental_step (body := methodDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos methodDeclaration = _
  rw [methodDeclaration, Doc.eval_choice, Doc.eval_choice, Doc.eval_choice,
    eval_methodPart (src := src) _ _ (by rfl), eval_methodPart (src := src) _ _ (by rfl),
    eval_methodPart (src := src) _ _ (by rfl), eval_methodPart (src := src) _ _ (by rfl)]
  simp only [methodCandidate, objectFirst, methodReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [bindReply_pure]
    cases memberMods src ctx pos d extra with
    | fail why => cases why <;> rfl
    | hit mods p tr =>
      simp only [import_bind_hit]
      cases ha : methodAsync ctx mods with
      | false =>
        simp only [ite_eq_left (show false = FunctionKind.ordinary.isAsync by rfl),
          ite_eq_left (show false = FunctionKind.generator.isAsync by rfl),
          ite_eq_right (show false ≠ FunctionKind.asyncFunction.isAsync by decide),
          ite_eq_right (show false ≠ FunctionKind.asyncGenerator.isAsync by decide)]
        have eq := chooseGenerator (src := src) (pos := pos) (d := d) names t.span.start p mods tr false ha
        rw [← eq]
        apply congrArg (choiceReply _)
        exact chooseLast _
      | true =>
        simp only [ite_eq_right (show true ≠ FunctionKind.ordinary.isAsync by decide),
          ite_eq_right (show true ≠ FunctionKind.generator.isAsync by decide),
          ite_eq_left (show true = FunctionKind.asyncFunction.isAsync by rfl),
          ite_eq_left (show true = FunctionKind.asyncGenerator.isAsync by rfl)]
        exact chooseGenerator names t.span.start p mods tr true ha

end Spec.TypeScript.Full
