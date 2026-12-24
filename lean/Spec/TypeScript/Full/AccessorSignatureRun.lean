import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AccessorTailRun
import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def accessorDone (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (getter : Bool) (kw : Token) (a : AccessorParts) (q : Nat) (first : Derivation) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then
      markReply .accessor_signature (if getter then "getter_body" else "setter_body") pos
        (prependReply first (bindReply
          (cutReply q (call .function_body (ctx.enter (.functionBody .ordinary)) q)) fun block stop =>
          .hit (accessorNode ctx getter kw a block.span.stop (some block)) stop {}))
    else markReply .accessor_signature (if getter then "getter" else "setter") pos
      (prependReply first (signatureFinish src ctx q call
        (fun stop => accessorNode ctx getter kw a stop none)))

def accessorStage {α : Type} (anchor : Nat) (first : Derivation) (a : Reply α)
    (next : α → Nat → Derivation → Reply Node) : Reply Node :=
  match cutReply anchor a with
  | .fail why => .fail why
  | .hit v p tr => next v p (first.append tr)

def accessorRead (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (getter : Bool) (head : Reply Token) : Reply Node :=
  match head with
  | .fail why => .fail why
  | .hit kw p tr => accessorStage p tr (accessorHeader src ctx p call)
      (accessorDone src ctx pos call getter kw)

def accessorReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => .fail .miss
  | .ok kw =>
    if kw.kind = .kwGet then accessorRead src ctx pos call true (accessorHead src ctx kw)
    else if kw.kind = .kwSet then accessorRead src ctx pos call false (accessorHead src ctx kw)
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem accessorStage_bind {α β : Type} (anchor : Nat) (first : Derivation) (a : Reply α)
    (f : α → Nat → Reply β) (next : β → Nat → Derivation → Reply Node) :
    accessorStage anchor first (bindReply a f) next =
      accessorStage anchor first a (fun x q tr => accessorStage anchor tr (f x q) next) := by
  cases a with
  | fail why => cases why <;> rfl
  | hit v q tr =>
    rw [import_bind_hit]
    conv => rhs; unfold accessorStage; simp only [cutReply]
    cases f v q with
    | fail why => cases why <;> rfl
    | hit => simp [accessorStage, cutReply, prependReply, Derivation.append]

theorem accessorStage_pure {α : Type} (anchor : Nat) (first : Derivation) (v : α) (q : Nat)
    (next : α → Nat → Derivation → Reply Node) :
    accessorStage anchor first (.hit v q {}) next = next v q first := by
  simp [accessorStage, cutReply, Derivation.append]

private theorem accessor_merge (getter : Bool) (head : Reply Token) :
    choiceReply (accessorBodyReply src ctx pos call getter head)
      (accessorPlainReply src ctx pos call getter head) =
        accessorRead src ctx pos call getter head := by
  cases head with
  | fail why => cases why <;> rfl
  | hit kw p front =>
    simp only [accessorBodyReply, accessorPlainReply, accessorRead, import_bind_hit]
    cases accessorHeader src ctx p call with
    | fail why => cases why <;> rfl
    | hit a q tr =>
      simp only [cutReply, import_bind_hit, prependReply_append, accessorStage, accessorDone,
        accessorBlock, accessorEnding]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
      | error => rfl
      | ok t =>
        by_cases brace : t.kind = .leftBrace
        case neg =>
          simp only [ite_eq_right brace]
          rfl
        simp only [ite_eq_left brace]
        cases call .function_body (ctx.enter (.functionBody .ordinary)) q with
        | fail why => cases why <;> rfl
        | hit => rfl

private theorem choice_end (a : Reply Node) : choiceReply a (.fail .miss) = a := by
  cases a with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem eval_accessorSignature :
    Doc.eval src.entry src.bytes call ctx pos accessorSignature = accessorReply src ctx pos call := by
  rw [accessorSignature, Doc.eval_choice, Doc.eval_choice, Doc.eval_choice,
    eval_accessorBodyPart (src := src) (ctx := ctx) ⟨"getter_body", by decide⟩ true rfl rfl,
    eval_accessorBodyPart (src := src) (ctx := ctx) ⟨"setter_body", by decide⟩ false rfl rfl,
    eval_accessorPart (src := src) (ctx := ctx) ⟨"getter", by decide⟩ true rfl rfl,
    eval_accessorPart (src := src) (ctx := ctx) ⟨"setter", by decide⟩ false rfl rfl, accessorReply]
  simp only [accessorLeadReply, accessorWord, ↓reduceIte, Bool.false_eq_true]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok kw =>
    by_cases get : kw.kind = .kwGet
    · have ne : kw.kind ≠ .kwSet := by rw [get]; decide
      simp only [ite_eq_left get, ite_eq_right ne]
      change choiceReply (accessorBodyReply src ctx pos call true (accessorHead src ctx kw))
        (choiceReply (accessorPlainReply src ctx pos call true (accessorHead src ctx kw))
          (.fail .miss)) = _
      rw [choice_end]
      exact accessor_merge _ _
    by_cases set : kw.kind = .kwSet
    · simp only [ite_eq_right get, ite_eq_left set]
      exact accessor_merge _ _
    simp only [ite_eq_right get, ite_eq_right set]
    rfl

theorem run_incremental_accessor_signature (d : Nat) (on : extra .accessor_signature = true) :
    Read.run (incremental extra) src (d + 1) .accessor_signature ctx pos =
      accessorReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := accessorSignature) on rfl (by decide), Read.eval]
  exact eval_accessorSignature (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
