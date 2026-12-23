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

def inferNameReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => inferNameToken ctx pos d t

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem missingInferName_reply :
    eval src (run (incremental extra) src d) ctx pos missingInferName =
      if ctx.flags.typeProbe then
        choiceReply (run grammar src d .private_name ctx pos)
          (.hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {})
      else .fail .miss := by
  have same : run (incremental extra) src d .private_name =
      run grammar src d .private_name := incremental_available (r := .private_name) rfl
  rw [missingInferName, eval, eval, eval, eval]
  cases probe : ctx.flags.typeProbe with
  | false => rfl
  | true =>
    simp only [↓reduceIte, eval_choice, eval_ref, same, eval_mapWithContext, eval_here]
    cases run grammar src d .private_name ctx pos with
    | fail why => cases why <;> rfl
    | hit => rfl

theorem eval_inferName_cut :
    eval src (run (incremental extra) src d) ctx pos (.cut inferName) =
      inferNameReply src ctx pos d := by
  have same : run (incremental extra) src d .identifier_reference =
      run grammar src d .identifier_reference := incremental_available (r := .identifier_reference) rfl
  rw [eval_cut, inferName, eval, eval, eval, eval, inferNameReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    simp only [inferNameToken, arrowName]
    by_cases valid : (ctx.flags.typeProbe || t.kind == .eof ||
        (NameRole.ordinary.accepts t.kind && ctx.permitsReference t.kind)) = true
    case neg => simp only [ite_eq_right valid]; erw [ite_eq_right valid]; rfl
    simp only [ite_eq_left valid, eval_choice, eval_ref, same, missingInferName_reply]
    erw [ite_eq_left valid]
    cases d with
    | zero => rfl
    | succ d =>
      rw [run_identifier_reference, hs, nameReply]
      by_cases ha : (NameRole.ordinary.accepts t.kind && ctx.permitsReference t.kind) = true
      · erw [ite_eq_left ha, ite_eq_left ha]; rfl
      · erw [ite_eq_right ha, ite_eq_right ha]
        by_cases hp : ctx.flags.typeProbe = true
        case neg => erw [ite_eq_right hp, ite_eq_right hp]; rfl
        · erw [ite_eq_left hp, ite_eq_left hp]
          rw [run_private_name, hs, Leaf.read]
          by_cases priv : t.kind = .privateIdentifier
          · rw [ite_eq_left (show t.kind = privateLeaf.token from priv), ite_eq_left priv]
            rfl
          · rw [ite_eq_right (show t.kind ≠ privateLeaf.token from priv), ite_eq_right priv]
            rfl

theorem inferName_committed : inferNameReply src ctx pos d ≠ .fail .miss := by
  let extra : Rule → Bool := fun _ => false
  rw [← eval_inferName_cut (extra := extra), eval_cut]
  cases eval src (run (incremental extra) src d) ctx pos inferName with
  | fail why => cases why <;> simp [cutReply]
  | hit => simp [cutReply]

theorem inferName_bounds {v : Node} {stop : Nat} {tr : Derivation}
    (hit : inferNameReply src ctx pos d = .hit v stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  unfold inferNameReply at hit
  cases hs : scan src pos .normal ctx.mode with
  | error e => rw [hs] at hit; contradiction
  | ok t =>
    have bounds := (scan_valid hs).1.1.bounds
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
