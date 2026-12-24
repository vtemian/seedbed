import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeDeclarationLead

namespace Spec.TypeScript.Full

open Initial

def namespaceLook (src : Read.Input) (ctx : Context) (pos : Nat) (kw : TokenKind) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if kw = .kwModule ∧ t.kind = .stringLiteral then .fail .miss
    else match typeNameCheck ctx kw t with
      | some atByte => .fail (.syntaxError atByte)
      | none => .hit t pos {}

def namespaceLead (src : Read.Input) (ctx : Context) (pos d : Nat) (kw : TokenKind) :
    Reply (Token × Node) :=
  bindReply (importWord src ctx pos kw) fun word p =>
    bindReply (namespaceLook src ctx p kw) fun _ q =>
      bindReply (cutReply q (Read.run grammar src d .identifier_reference ctx q)) fun ident stop =>
        .hit (word, ident) stop {}

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {kw : TokenKind}

theorem namespaceLead_ordinary (ne : kw ≠ .kwModule) :
    namespaceLead src ctx pos d kw = typeDeclarationLead src ctx pos d kw := by
  simp only [namespaceLead, namespaceLook, ne, false_and, ↓reduceIte,
    typeDeclarationLead, typeNameLook]
  rfl

theorem eval_namespaceLook (nt : kw ≠ .kwType) :
    Doc.eval (owner := .namespace_body) src.entry src.bytes call ctx pos
      (.validate (fun c t =>
        if t.kind == .eof || typeParameterName c t then none else some t.span.start)
        (.guard (fun _ t => kw != .kwModule || t.kind != .stringLiteral) (.peek .normal))) =
        namespaceLook src ctx pos kw := by
  rw [Doc.eval, Doc.eval, Doc.eval, namespaceLook]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hm : kw = .kwModule <;> by_cases hs : t.kind = .stringLiteral <;>
      cases hn : (t.kind == .eof || typeParameterName ctx t) <;>
      simp [typeNameCheck, nt, hm, hs, hn] <;> by_cases ht : typeParameterName ctx t <;>
      simp [ht]

end Spec.TypeScript.Full
