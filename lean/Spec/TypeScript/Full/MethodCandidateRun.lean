import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ObjectHeadRun

namespace Spec.TypeScript.Full

open Initial

def methodAsync (ctx : Context) (mods : Option (Items Node)) : Bool :=
  match ctx.flags.classMember with
  | some flags => flags.isAsync
  | none => mods.any fun ms => ms.values.any fun m => m.kind == .asyncKeyword

def methodDelimiter (src : Read.Input) (ctx : Context) (pos : Nat) (gen : Bool) : Reply Unit :=
  if gen then .hit () pos {} else
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t => if signatureAhead t.kind then .hit () pos {} else .fail .miss

def methodAfterName (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kind : FunctionKind) (start : Nat) (mods : Option (Items Node))
    (star : Option Node) (key : Node) : Reply Node :=
  bindReply (objectMarks src ctx pos ctx.flags.classMember.isNone) fun marks p =>
    bindReply (methodDelimiter src ctx p kind.isGenerator) fun _ q =>
      functionTypes src ctx q d call kind q false
        (fun ts ps ty => .declaration (Node.method ctx start mods star key marks.1 marks.2 ts ps ty))

def methodRead (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kind : FunctionKind) (start : Nat) (mods : Option (Items Node)) (star : Option Node) : Reply Node :=
  let key := call .property_name ctx pos
  bindReply (if kind.isGenerator then cutReply pos key else key) fun key p =>
    methodAfterName src ctx p d call kind start mods star key

def methodTry (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kind : FunctionKind) (start : Nat) (mods : Option (Items Node)) : Reply Node :=
  bindReply (functionStarReply src ctx pos kind.isGenerator) fun star p =>
    methodRead src ctx p d call kind start mods star

def methodCandidate (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (label : String) (kind : FunctionKind) : Reply Node :=
  markReply .method_declaration label pos
    (bindReply (objectFirst src ctx pos) fun first p =>
      bindReply (memberMods src ctx p d extra) fun mods q =>
        if methodAsync ctx mods = kind.isAsync then
          methodTry src ctx q d (Read.run (incremental extra) src d) kind first.span.start mods
        else .fail .miss)

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {call : Call Value}
  {kind : FunctionKind} {extra : Rule → Bool}

private theorem eval_methodStart :
    Doc.eval src.entry src.bytes call ctx pos (methodStart kind) =
      methodDelimiter src ctx pos kind.isGenerator := by
  rw [methodStart, methodDelimiter]
  split
  · rw [Doc.eval_map, Doc.eval_here]
    rfl
  rw [Doc.eval_map, eval_signatureStart (src := src)]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => cases h : signatureAhead t.kind <;> simp [h, bindReply, Derivation.append]

private theorem methodKeyRun :
    Doc.eval src.entry src.bytes call ctx pos (methodKey kind) =
      bindReply (if kind.isGenerator then cutReply pos (call .property_name ctx pos)
        else call .property_name ctx pos) (fun key p =>
          bindReply (objectMarks src ctx p ctx.flags.classMember.isNone) fun marks q =>
            .hit (key, marks) q {}) := by
  simp only [methodKey, Doc.eval_seq, eval_objectQuestion (src := src), eval_methodBang (src := src), objectMarks,
    bindReply_assoc, bindReply_pure]
  cases kind.isGenerator <;> simp only [Bool.false_eq_true, ↓reduceIte, Doc.eval_cut, Doc.eval_ref]

private theorem guardedMods (k : Option (Items Node) → Nat → Reply Node) :
    bindReply (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (methodModifiers kind)) k =
      bindReply (memberMods src ctx pos d extra) (fun mods p =>
        if methodAsync ctx mods = kind.isAsync then k mods p else .fail .miss) := by
  rw [methodModifiers, Doc.eval, eval_memberModifiers (src := src)]
  cases memberMods src ctx pos d extra with
  | fail => rfl
  | hit mods p tr =>
    change bindReply (if (methodAsync ctx mods == kind.isAsync) then .hit mods p tr else .fail .miss) k = _
    by_cases h : methodAsync ctx mods = kind.isAsync <;> simp [h, bindReply]

theorem eval_methodPart (label : Alternative .method_declaration) (kind : FunctionKind)
    (active : enabled .method_declaration label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (methodPart label kind) =
      methodCandidate src ctx pos d extra label.val kind := by
  rw [methodPart, Doc.eval_tag, ite_eq_left active]
  simp only [Doc.eval_importMap, Doc.eval_seq, eval_objectFirst (src := src), guardedMods, eval_functionStar (src := src), methodKeyRun,
    eval_methodStart (src := src), Doc.eval_cut, bindReply_assoc, bindReply_pure, methodCandidate, methodTry,
    methodRead, methodAfterName]
  congr 1
  congr 1
  funext first p
  congr 1
  funext mods q
  split
  · congr 1
    funext star x
    congr 1
    funext key y
    congr 1
    funext marks z
    congr 1
    funext _ u
    exact eval_signatureWithBody (src := src) (Node.method ctx first.span.start mods star key marks.1 marks.2)
  rfl

end Spec.TypeScript.Full
