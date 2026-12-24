import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.HeritageLeadRun
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Suffix

namespace Spec.TypeScript.Full

open Initial

def heritageFallback (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => if t.kind = .less then call .type_arguments ctx pos else .fail .miss

def heritageBaseReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (head : Node) : Reply Node :=
  if head.kind != .expressionWithTypeArguments then
    bindReply (optReply pos (heritageFallback src ctx pos call))
      fun types stop => .hit (head.heritageBase ctx types stop) stop {}
  else .hit head pos {}

def heritageElementReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  markReply .heritage_element "base" pos
    (bindReply (heritageStartReply src ctx pos) fun _ p =>
      bindReply (call .left_hand_side ctx p) fun head q =>
        heritageBaseReply src ctx q call head)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private theorem eval_heritageFallback :
    Doc.eval (owner := .heritage_element) src.entry src.bytes call ctx pos
        (.map Prod.snd (.seq (nextKind .less) (.ref .type_arguments))) =
      heritageFallback src ctx pos call := by
  rw [Doc.eval, Doc.eval, nextKind, Doc.eval, Doc.eval, heritageFallback]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .less
    case neg => simp [h]
    simp only [beq_iff_eq, ite_eq_left h, Doc.eval_ref]
    cases call .type_arguments ctx pos <;> simp [Derivation.append]

private theorem heritageBase_bind (head : Node) :
    bindReply (if head.kind != .expressionWithTypeArguments then
        bindReply (optReply pos (heritageFallback src ctx pos call)) fun types stop =>
          .hit (head, types) stop {}
      else .hit (head, none) pos {})
      (fun a stop => .hit (a.1.heritageBase ctx a.2 stop) stop {}) =
        heritageBaseReply src ctx pos call head := by
  by_cases h : head.kind = .expressionWithTypeArguments
  · simp [heritageBaseReply, h, bindReply_pure, Node.heritageBase]
  simp [heritageBaseReply, h, bindReply_assoc, bindReply_pure]

theorem eval_heritageElement :
    Doc.eval src.entry src.bytes call ctx pos heritageElement = heritageElementReply src ctx pos call := by
  have on : enabled .heritage_element ⟨"base", by decide⟩ ctx = true := rfl
  simp only [heritageElement, Doc.eval_tag, ite_eq_left on, Doc.eval_importMap, Doc.eval_seq, eval_heritageStart (src := src),
    Doc.eval_suffix, Doc.eval_ref, Doc.eval_here, bindReply_assoc, bindReply_pure, heritageElementReply]
  apply congrArg
  apply congrArg
  funext _ p
  apply congrArg
  funext head q
  rw [eval_heritageFallback (src := src)]
  exact heritageBase_bind head

theorem run_incremental_heritage_element (d : Nat) (on : extra .heritage_element = true) :
    Read.run (incremental extra) src (d + 1) .heritage_element ctx pos =
      heritageElementReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := heritageElement) on rfl (by decide), Read.eval]
  exact eval_heritageElement (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
