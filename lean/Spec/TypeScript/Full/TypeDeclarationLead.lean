import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def typeNameCheck (ctx : Context) (keyword : TokenKind) (t : Token) : Option Nat :=
  if keyword == .kwType && t.precedingLineBreak then some t.span.start
  else if t.kind == .eof || typeParameterName ctx t then none else some t.span.start

def typeNameLook (src : Read.Input) (ctx : Context) (pos : Nat) (keyword : TokenKind) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => match typeNameCheck ctx keyword t with
    | some offset => .fail (.syntaxError offset)
    | none => .hit t pos {}

def typeDeclarationLead (src : Read.Input) (ctx : Context) (pos d : Nat) (keyword : TokenKind) :
    Reply (Token × Node) :=
  bindReply (importWord src ctx pos keyword) fun kw p =>
    bindReply (typeNameLook src ctx p keyword) fun _ q =>
      bindReply (cutReply q (Read.run grammar src d .identifier_reference ctx q)) fun ident stop =>
        .hit (kw, ident) stop {}

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
  {extra : Rule → Bool} {r : Rule} {keyword : TokenKind}

theorem eval_typeNameLook :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos
      (.validate (fun c t =>
        if keyword == .kwType && t.precedingLineBreak then some t.span.start
        else if t.kind == .eof || typeParameterName c t then none else some t.span.start)
        (.peek .normal)) =
        typeNameLook src ctx pos keyword := by
  rw [Doc.eval, Doc.eval, typeNameLook]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases line : (keyword == .kwType && t.precedingLineBreak) = true
    · simp only [typeNameCheck, ite_eq_left line]
    by_cases token : (t.kind == .eof || typeParameterName ctx t) = true <;>
      simp only [typeNameCheck, ite_eq_right line, token, Bool.false_eq_true, ↓reduceIte]

theorem eval_typeDeclarationHead (d : Nat) (ne : keyword ≠ .eof) :
    Doc.eval (owner := r) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (typeDeclarationHead keyword) =
      bindReply (typeDeclarationLead src ctx pos d keyword) (fun lead q =>
        bindReply (optReply q (Read.run (incremental extra) src d .type_parameters ctx q))
          fun ps stop => .hit (lead.1, lead.2, ps) stop {}) := by
  have same : Read.run (incremental extra) src d .identifier_reference =
      Read.run grammar src d .identifier_reference := Read.incremental_available rfl
  simp only [typeDeclarationHead, Doc.eval_seq, eval_importWord (src := src) ne, Doc.eval_map, eval_typeNameLook (src := src),
    Doc.eval_cut, Doc.eval_opt, Doc.eval_ref, same, typeDeclarationLead, bindReply_assoc, bindReply_pure]

end Spec.TypeScript.Full
