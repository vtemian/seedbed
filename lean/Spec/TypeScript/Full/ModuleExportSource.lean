import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModuleSourceRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos start d : Nat} {call : Call Value}
  {typed : Bool} {clause : Option Node}

private theorem from_committed :
    Doc.eval (owner := .export_declaration) src.entry src.bytes call ctx pos moduleFrom ≠ .fail .miss := by
  rw [eval_moduleFrom (src := src), fromToken]
  split
  · simp [bindReply]
  next t _ =>
    split
    · split
      · simp [bindReply]
      · rw [import_bind_hit]
        cases h : recoverExpression src ctx t.span.stop (call .module_specifier ctx t.span.stop) with
        | fail why => cases why <;> first | exact False.elim (recover_committed _ h) | simp [prependReply]
        | hit => simp [prependReply]
    · simp [bindReply]

private theorem exportSource_committed :
    Doc.eval src.entry src.bytes call ctx pos exportSource ≠ .fail .miss := by
  rw [exportSource, Doc.eval, Doc.eval]
  cases h : Doc.eval (owner := .export_declaration) src.entry src.bytes call ctx pos moduleFrom with
  | fail why => cases why <;> first | exact False.elim (from_committed h) | simp
  | hit v q tr =>
    simp only [Doc.eval_opt]
    cases Doc.eval (owner := .export_declaration) src.entry src.bytes call ctx q (attachedAttributes false) with
    | fail why => cases why <;> simp [optReply]
    | hit => simp [optReply]

private def optionSource (src : Read.Input) (ctx : Context) (pos : Nat)
    (call : Call Value) : Reply (Option ExportSource) :=
  bindReply (Doc.eval src.entry src.bytes call ctx pos exportSource) fun pair p => .hit (some pair) p {}

private theorem eval_sourceOption :
    Doc.eval src.entry src.bytes call ctx pos (exportFrom false) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .kwFrom then optionSource src ctx pos call else .hit none pos {} := by
  simp only [exportFrom, Bool.false_eq_true, ↓reduceIte, Doc.eval_opt, Doc.eval_map, Doc.eval_seq,
    nextKind, optionSource]
  rw [Doc.eval, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .kwFrom
    case neg => simp [h, bindReply, optReply]
    simp only [h, beq_self_eq_true, ↓reduceIte, bindReply_pure]
    cases he : Doc.eval src.entry src.bytes call ctx pos exportSource with
    | fail why => cases why <;> first | rfl | exact False.elim (exportSource_committed he)
    | hit => simp [bindReply, optReply, Derivation.append]

private def afterSource (src : Read.Input) (ctx : Context) (start d : Nat) (typed : Bool)
    (clause : Option Node) (pair : Option ExportSource) (p : Nat) : Reply Node :=
  moduleFinish src (ctx.enter .exportBody) p d
    (fun stop => Node.reExport ctx ⟨start, stop⟩ typed clause pair)

private theorem export_required :
    bindReply (optionSource src (ctx.enter .exportBody) pos call)
        (afterSource src ctx start d typed clause) =
      sourceFrom src ctx start pos d (.exporting typed clause) true call := by
  rw [← sourceFrom_required]
  simp only [optionSource, exportSource, Doc.eval_map, Doc.eval_seq, eval_moduleFrom (src := src),
    bindReply_assoc, bindReply_pure, sourceOperand]
  apply congrArg (bindReply _)
  funext _ q
  apply congrArg (bindReply _)
  funext value p
  exact eval_sourceAttached (src := src) (r := .export_declaration) (ctx := ctx) (start := start)
    (call := call) (d := d) (pos := p) (.exporting typed clause) value

theorem eval_sourceFrom (required : Bool) :
    bindReply (Doc.eval src.entry src.bytes call (ctx.enter .exportBody) pos (exportFrom required))
        (fun pair p => moduleFinish src (ctx.enter .exportBody) p d
          (fun stop => Node.reExport ctx ⟨start, stop⟩ typed clause pair)) =
      sourceFrom src ctx start pos d (.exporting typed clause) required call := by
  cases required with
  | true =>
    rw [exportFrom, ite_eq_left rfl, Doc.eval_map]
    exact export_required
  | false =>
    rw [eval_sourceOption (src := src)]
    cases h : Doc.Reader.scan ⟨(ctx.enter .exportBody).mode, src.entry⟩ src.bytes pos .normal with
    | error =>
      simp only [sourceFrom, show moduleScope ctx (SourceOwner.exporting typed clause).exported =
        ctx.enter .exportBody by rfl, h]
      rfl
    | ok t =>
      simp only
      by_cases good : t.kind = .kwFrom
      case neg =>
        rw [ite_eq_right good, bindReply_pure]
        simp only [sourceFrom, show moduleScope ctx (SourceOwner.exporting typed clause).exported =
          ctx.enter .exportBody by rfl, h, ite_eq_right good, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [ite_eq_left good]
      change bindReply _ (afterSource src ctx start d typed clause) = _
      rw [export_required]
      simp only [sourceFrom, show moduleScope ctx (SourceOwner.exporting typed clause).exported =
        ctx.enter .exportBody by rfl, h, ite_eq_left good]

end Spec.TypeScript.Full
