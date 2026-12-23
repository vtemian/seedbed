import Spec.TypeScript.Full.AccessorLeadRun
import Spec.TypeScript.Full.SignatureTailRun
import Spec.TypeScript.Full.AccessorSignatureEval

namespace Spec.TypeScript.Full

open Initial

abbrev AccessorParts := Node × Option Delimited × Delimited × Option Node

def accessorReturn (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply (Option Node) :=
  optReply pos (match scan src pos .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t => if t.kind = .colon then call .signature_return ctx pos else .fail .miss)

def accessorHeader (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply AccessorParts :=
  bindReply (call .property_name ctx pos) fun key p =>
    bindReply (optReply p (call .type_parameters ctx p)) fun types q =>
      bindReply (callableParametersReply src ctx q false call) fun params u =>
        bindReply (accessorReturn src ctx u call) fun ty v =>
          .hit (key, types, params, ty) v {}

def accessorBlock (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then cutReply pos (call .function_body (ctx.enter (.functionBody .ordinary)) pos)
    else .fail .miss

def accessorEnding (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Nat :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then .fail (.syntaxError t.span.start)
    else memberStopReply src ctx pos call

def accessorNode (ctx : Context) (getter : Bool) (kw : Token) (a : AccessorParts)
    (stop : Nat) (body : Option Node) : Node :=
  Node.accessor ctx getter kw a.1 a.2.1 a.2.2.1 a.2.2.2 stop body

def accessorBodyReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (getter : Bool) (head : Reply Token) : Reply Node :=
  markReply .accessor_signature (if getter then "getter_body" else "setter_body") pos
    (bindReply head fun kw p => bindReply (accessorHeader src ctx p call) fun a q =>
      bindReply (accessorBlock src ctx q call) fun block stop =>
        .hit (accessorNode ctx getter kw a block.span.stop (some block)) stop {})

def accessorPlainReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (getter : Bool) (head : Reply Token) : Reply Node :=
  markReply .accessor_signature (if getter then "getter" else "setter") pos
    (bindReply head fun kw p => bindReply (cutReply p (accessorHeader src ctx p call)) fun a q =>
      bindReply (accessorEnding src ctx q call) fun stop k =>
        .hit (accessorNode ctx getter kw a stop none) k {})

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}

private theorem eval_accessorBlock :
    eval (owner := .accessor_signature) src call ctx pos
        (show Body .accessor_signature Node from .map Prod.snd (.seq (nextKind .leftBrace)
          (.cut (.within (.functionBody .ordinary) (.ref .function_body))))) =
      accessorBlock src ctx pos call := by
  rw [eval, eval, nextKind, eval, eval, accessorBlock]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .leftBrace
    case neg => simp [h]
    simp only [beq_iff_eq, ite_eq_left h, eval_cut, eval_within, eval_ref]
    cases cutReply pos (call .function_body (ctx.enter (.functionBody .ordinary)) pos) <;>
      simp [Derivation.append]

private theorem eval_accessorEnding :
    eval src call ctx pos accessorStop = accessorEnding src ctx pos call := by
  rw [accessorStop, eval, eval, eval, eval, accessorEnding]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .leftBrace
    · simp [h]
    simp only [beq_iff_eq, ite_eq_right h, eval_memberStop]
    cases memberStopReply src ctx pos call <;> simp [Derivation.append]

private theorem accessor_cut_end :
    cutReply start (accessorEnding src ctx pos call) = accessorEnding src ctx pos call := by
  rw [accessorEnding]
  split
  · rfl
  split
  · rfl
  exact cut_memberStopReply

private theorem eval_accessorTailWith {α : Type} (ending : Body .accessor_signature α) :
    eval src call ctx pos (accessorTailWith ending) =
      bindReply (accessorHeader src ctx pos call) fun a q =>
        bindReply (eval src call ctx q ending) fun last k =>
          .hit (a.1, a.2.1, a.2.2.1, a.2.2.2, last) k {} := by
  simp only [accessorTailWith, eval_seq, eval_ref, eval_opt, eval_memberParameters,
    returnAfter_result, accessorHeader, accessorReturn, bindReply_assoc, bindReply_pure]
  rfl

theorem eval_accessorBodyPart (label : Alternative .accessor_signature) (getter : Bool)
    (on : enabled .accessor_signature label ctx = true)
    (tag : label.val = if getter then "getter_body" else "setter_body") :
    eval src call ctx pos (accessorBodyPart label getter) =
      accessorBodyReply src ctx pos call getter (accessorLeadReply src ctx pos getter) := by
  simp only [accessorBodyPart, accessorKeyword, eval_tag, ite_eq_left on, tag, eval_importMap,
    eval_seq, eval_accessorLead, eval_accessorTailWith, eval_accessorBlock, bindReply_assoc,
    bindReply_pure, accessorBodyReply, accessorNode]

theorem eval_accessorPart (label : Alternative .accessor_signature) (getter : Bool)
    (on : enabled .accessor_signature label ctx = true)
    (tag : label.val = if getter then "getter" else "setter") :
    eval src call ctx pos (accessorPart label getter) =
      accessorPlainReply src ctx pos call getter (accessorLeadReply src ctx pos getter) := by
  simp only [accessorPart, accessorKeyword, accessorTail, eval_tag, ite_eq_left on, tag, eval_importMap,
    eval_seq, eval_accessorLead, eval_cut, eval_accessorTailWith, eval_accessorEnding, import_cut_bind,
    accessor_cut_end, import_cut_hit, bindReply_assoc, bindReply_pure, accessorPlainReply, accessorNode]

end Spec.TypeScript.Full
