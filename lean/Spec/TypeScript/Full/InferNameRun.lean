import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.InferTypeEval
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.LiteralEval
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def inferNameToken (ctx : Context) (pos d : Nat) (t : Token) : Reply Node :=
  let named := arrowName ctx t.kind
  if ctx.flags.typeProbe || t.kind == .eof || named then
    if d = 0 then .fail .exhausted
    else if named then
      .hit (Node.inContext ctx t.span .identifier (.derived .nil)) t.span.stop
        ⟨[t], [⟨.identifier_reference, "name", pos, t.span.stop⟩]⟩
    else if ctx.flags.typeProbe then
      if t.kind = .privateIdentifier then privateLeaf.hit ctx pos t
      else .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
    else .fail (.syntaxError pos)
  else .fail (.syntaxError t.span.start)

def inferNameReply (src : Read.Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => inferNameToken ctx pos d t

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem missingInferName_reply :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos missingInferName =
      if ctx.flags.typeProbe then
        choiceReply (Read.run grammar src d .private_name ctx pos)
          (.hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {})
      else .fail .miss := by
  have same : Read.run (incremental extra) src d .private_name =
      Read.run grammar src d .private_name := Read.incremental_available (r := .private_name) rfl
  rw [missingInferName, Doc.eval, Doc.eval, Doc.eval, Doc.eval]
  cases probe : ctx.flags.typeProbe with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Doc.eval_choice, Doc.eval_ref, same, Doc.eval_mapWithContext, Doc.eval_here]
    cases Read.run grammar src d .private_name ctx pos with
    | fail why => cases why <;> rfl
    | hit => rfl

theorem eval_inferName_cut :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (.cut inferName) =
      inferNameReply src ctx pos d := by
  have same : Read.run (incremental extra) src d .identifier_reference =
      Read.run grammar src d .identifier_reference := Read.incremental_available (r := .identifier_reference) rfl
  rw [Doc.eval_cut, inferName, Doc.eval, Doc.eval, Doc.eval, Doc.eval, inferNameReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [inferNameToken, arrowName]
    by_cases valid : (ctx.flags.typeProbe || t.kind == .eof ||
        (NameRole.ordinary.accepts t.kind && ctx.permitsReference t.kind)) = true
    case neg => simp only [ite_eq_right valid]; erw [ite_eq_right valid]; rfl
    simp only [ite_eq_left valid, Doc.eval_choice, Doc.eval_ref, same, missingInferName_reply]
    erw [ite_eq_left valid]
    cases d with
    | zero => rfl
    | succ d =>
      rw [Read.run_identifier_reference, hs, nameReply]
      by_cases ha : (NameRole.ordinary.accepts t.kind && ctx.permitsReference t.kind) = true
      · erw [ite_eq_left ha, ite_eq_left ha]; rfl
      · erw [ite_eq_right ha, ite_eq_right ha]
        by_cases hp : ctx.flags.typeProbe = true
        case neg => erw [ite_eq_right hp, ite_eq_right hp]; rfl
        · erw [ite_eq_left hp, ite_eq_left hp]
          rw [Read.run_private_name, hs, Leaf.read]
          by_cases priv : t.kind = .privateIdentifier
          · rw [ite_eq_left (show t.kind = privateLeaf.token from priv), ite_eq_left priv]
            rfl
          · rw [ite_eq_right (show t.kind ≠ privateLeaf.token from priv), ite_eq_right priv]
            rfl

theorem inferName_committed : inferNameReply src ctx pos d ≠ .fail .miss := by
  let extra : Rule → Bool := fun _ => false
  rw [← eval_inferName_cut (src := src) (extra := extra), Doc.eval_cut]
  cases Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos inferName with
  | fail why => cases why <;> simp [cutReply]
  | hit => simp [cutReply]

theorem inferName_bounds {v : Node} {stop : Nat} {tr : Derivation}
    (hit : inferNameReply src ctx pos d = .hit v stop tr) :
    pos ≤ stop ∧ stop ≤ src.bytes.length := by
  unfold inferNameReply at hit
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error e => rw [hs] at hit; contradiction
  | ok t =>
    have bounds := (Read.scan_valid (src := src) hs).1.1.bounds
    rw [hs] at hit
    simp only [inferNameToken, Leaf.hit] at hit
    split at hit
    · split at hit
      · contradiction
      split at hit
      · cases hit; exact bounds
      split at hit
      · split at hit
        · cases hit; exact bounds
        · cases hit; exact ⟨Nat.le_refl _, Nat.le_trans bounds.1 bounds.2⟩
      · contradiction
    · contradiction

end Spec.TypeScript.Full
