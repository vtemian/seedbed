import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AccessorLeadRun
import Spec.TypeScript.Full.SignatureTailRun
import Spec.TypeScript.Full.AccessorSignatureEval

namespace Spec.TypeScript.Full

open Initial

abbrev AccessorParts := Node × Option Delimited × Delimited × Option Node

def accessorReturn (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply (Option Node) :=
  optReply pos (match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t => if t.kind = .colon then call .signature_return ctx pos else .fail .miss)

def accessorHeader (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply AccessorParts :=
  bindReply (call .property_name ctx pos) fun key p =>
    bindReply (optReply p (call .type_parameters ctx p)) fun types q =>
      bindReply (callableParametersReply src ctx q false call) fun params u =>
        bindReply (accessorReturn src ctx u call) fun ty v =>
          .hit (key, types, params, ty) v {}

def accessorBlock (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then cutReply pos (call .function_body (ctx.enter (.functionBody .ordinary)) pos)
    else .fail .miss

def accessorEnding (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Nat :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then .fail (.syntaxError t.span.start)
    else memberStopReply src ctx pos call

def accessorNode (ctx : Context) (getter : Bool) (kw : Token) (a : AccessorParts)
    (stop : Nat) (body : Option Node) : Node :=
  Node.accessor ctx getter kw a.1 a.2.1 a.2.2.1 a.2.2.2 stop body

def accessorBodyReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (getter : Bool) (head : Reply Token) : Reply Node :=
  markReply .accessor_signature (if getter then "getter_body" else "setter_body") pos
    (bindReply head fun kw p => bindReply (accessorHeader src ctx p call) fun a q =>
      bindReply (accessorBlock src ctx q call) fun block stop =>
        .hit (accessorNode ctx getter kw a block.span.stop (some block)) stop {})

def accessorPlainReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (getter : Bool) (head : Reply Token) : Reply Node :=
  markReply .accessor_signature (if getter then "getter" else "setter") pos
    (bindReply head fun kw p => bindReply (cutReply p (accessorHeader src ctx p call)) fun a q =>
      bindReply (accessorEnding src ctx q call) fun stop k =>
        .hit (accessorNode ctx getter kw a stop none) k {})

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}

private theorem eval_accessorBlock :
    Doc.eval (owner := .accessor_signature) src.entry src.bytes call ctx pos
        (show Body .accessor_signature Node from .map Prod.snd (.seq (nextKind .leftBrace)
          (.cut (.within (.functionBody .ordinary) (.ref .function_body))))) =
      accessorBlock src ctx pos call := by
  rw [Doc.eval, Doc.eval, nextKind, Doc.eval, Doc.eval, accessorBlock]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .leftBrace
    case neg => simp [h]
    simp only [beq_iff_eq, ite_eq_left h, Doc.eval_cut, Doc.eval_within, Doc.eval_ref]
    cases cutReply pos (call .function_body (ctx.enter (.functionBody .ordinary)) pos) <;>
      simp [Derivation.append]

private theorem eval_accessorEnding :
    Doc.eval src.entry src.bytes call ctx pos accessorStop = accessorEnding src ctx pos call := by
  rw [accessorStop, Doc.eval, Doc.eval, Doc.eval, Doc.eval, accessorEnding]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .leftBrace
    · simp [h]
    simp only [beq_iff_eq, ite_eq_right h, eval_memberStop (src := src)]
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
    Doc.eval src.entry src.bytes call ctx pos (accessorTailWith ending) =
      bindReply (accessorHeader src ctx pos call) fun a q =>
        bindReply (Doc.eval src.entry src.bytes call ctx q ending) fun last k =>
          .hit (a.1, a.2.1, a.2.2.1, a.2.2.2, last) k {} := by
  simp only [accessorTailWith, Doc.eval_seq, Doc.eval_ref, Doc.eval_opt, eval_memberParameters (src := src),
    returnAfter_result, accessorHeader, accessorReturn, bindReply_assoc, bindReply_pure]
  rfl

theorem eval_accessorBodyPart (label : Alternative .accessor_signature) (getter : Bool)
    (on : enabled .accessor_signature label ctx = true)
    (tag : label.val = if getter then "getter_body" else "setter_body") :
    Doc.eval src.entry src.bytes call ctx pos (accessorBodyPart label getter) =
      accessorBodyReply src ctx pos call getter (accessorLeadReply src ctx pos getter) := by
  simp only [accessorBodyPart, accessorKeyword, Doc.eval_tag, ite_eq_left on, tag, Doc.eval_importMap,
    Doc.eval_seq, eval_accessorLead (src := src), eval_accessorTailWith (src := src), eval_accessorBlock (src := src), bindReply_assoc,
    bindReply_pure, accessorBodyReply, accessorNode]

theorem eval_accessorPart (label : Alternative .accessor_signature) (getter : Bool)
    (on : enabled .accessor_signature label ctx = true)
    (tag : label.val = if getter then "getter" else "setter") :
    Doc.eval src.entry src.bytes call ctx pos (accessorPart label getter) =
      accessorPlainReply src ctx pos call getter (accessorLeadReply src ctx pos getter) := by
  simp only [accessorPart, accessorKeyword, accessorTail, Doc.eval_tag, ite_eq_left on, tag, Doc.eval_importMap,
    Doc.eval_seq, eval_accessorLead (src := src), Doc.eval_cut, eval_accessorTailWith (src := src), eval_accessorEnding (src := src), import_cut_bind,
    accessor_cut_end, import_cut_hit, bindReply_assoc, bindReply_pure, accessorPlainReply, accessorNode]

end Spec.TypeScript.Full
