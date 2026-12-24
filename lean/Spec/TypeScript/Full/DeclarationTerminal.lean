import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.DeclarationVariableRun

namespace Spec.TypeScript.Full

open Initial

def namedDeclaration (ctx : Context) (t : Token) : Bool :=
  !t.precedingLineBreak && arrowName ctx t.kind

def exportDeclarationNext (src : Read.Input) (ctx : Context) (next : Token) : Bool :=
  if exportLead next.kind then true
  else if next.kind = .kwType then
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next.span.stop .normal with
    | .error _ => false
    | .ok third => exportLead third.kind || namedDeclaration ctx third
  else false

def declarationTerminal (src : Read.Input) (ctx : Context) (pos : Nat)
    (word next : Token) : Bool :=
  if word.kind = .kwFunction ∨ word.kind = .kwClass then true
  else if word.kind = .kwType ∨ word.kind = .kwInterface then namedDeclaration ctx next
  else if word.kind = .kwDeclare then !next.precedingLineBreak && next.kind == .kwType
  else if word.kind = .kwExport then exportDeclarationNext src ctx next
  else if word.kind = .kwEnum ∨ word.kind = .kwConst then true
  else if word.kind = .kwModule ∨ word.kind = .kwNamespace then
    !next.precedingLineBreak && (arrowName ctx next.kind || next.kind == .stringLiteral)
  else if word.kind = .kwGlobal then
    next.kind == .leftBrace || next.kind == .identifier || next.kind == .kwExport
  else if word.kind = .kwImport then staticImportStart next
  else (variableAhead src ctx pos).isSome

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat}
  {r : Rule} {word next : Token}

private def exportProbe : Body r Token :=
  let direct : Body r Token := .guard (fun _ t => exportLead t.kind) (.peek .normal)
  let typed : Body r Token := .map Prod.fst (.seq (tok .kwType)
    (.choice direct (.guard (fun _ t => !t.precedingLineBreak) referenceToken)))
  .choice direct typed

private theorem refScan (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos referenceToken =
      if arrowName ctx word.kind then .hit word word.span.stop {tokens := [word]} else .fail .miss := by
  by_cases hn : NameRole.ordinary.accepts word.kind = true
  · cases allowed : ctx.permitsReference word.kind <;>
      simp [referenceToken, Doc.eval, hs, hn, NameRole.accepts_ne_eof hn, jsxEscape, allowed, arrowName]
  · simp [referenceToken, Doc.eval, hs, hn, arrowName]

private theorem exportLook (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok next) :
    lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx pos exportProbe) =
      declarationCheck start (exportDeclarationNext src ctx next) := by
  by_cases direct : exportLead next.kind = true
  · simp [exportProbe, exportDeclarationNext, direct, Doc.eval, hn, declarationCheck, lookReply]
  by_cases tk : next.kind = .kwType
  · rw [tk] at direct
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next.span.stop .normal with
    | error =>
      simp [exportProbe, exportDeclarationNext, direct, Doc.eval, tok, hn, tk, hs, declarationCheck,
        lookReply, Failure.speculate]
    | ok third =>
      cases he : exportLead third.kind <;>
        cases hr : arrowName ctx third.kind <;> cases hl : third.precedingLineBreak <;>
          simp [exportProbe, exportDeclarationNext, direct, Doc.eval, tok, hn, tk, hs,
            he, hl, hr, refScan hs, namedDeclaration, declarationCheck, lookReply, Failure.speculate]
  simp [exportProbe, exportDeclarationNext, direct, tk, Doc.eval, tok, hn, declarationCheck,
    lookReply, Failure.speculate]

private theorem exportSelected (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word)
    (hk : word.kind = .kwExport) :
    lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationLead) =
      lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx word.span.stop exportProbe) := by
  have vars := variableLeadMiss (r := r) (call := call) hs (by rw [hk]; rfl)
  let exported : Body r Token := .map Prod.fst (.seq (tok .kwExport) exportProbe)
  have pick : Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationLead =
      choiceReply (Doc.eval src.entry src.bytes call ctx pos exported) (.fail .miss) := by
    rw [declarationLead]
    simp only [Doc.eval_choice]
    simp [vars, Doc.eval, tok, hs, hk, choiceReply, exported, exportProbe]
  rw [pick]
  have keep (x : Reply Token) : choiceReply x (.fail .miss) = x := by
    cases x with
    | fail why => cases why <;> rfl
    | hit => rfl
  unfold exported
  rw [keep, Doc.eval_map, Doc.eval_seq, eval_importToken (src := src) (by decide : TokenKind.kwExport ≠ .eof),
    importToken, hs]
  simp only [ite_eq_left hk, import_bind_hit]
  cases Doc.eval (owner := r) src.entry src.bytes call ctx word.span.stop exportProbe <;> rfl

private theorem checkNamed (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal = .ok next)
    (hk : word.kind = .kwType ∨ word.kind = .kwInterface) :
    lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationLead) =
      declarationCheck start (namedDeclaration ctx next) := by
  have vars := variableLead_named (r := r) (call := call) hs hk
  rcases hk with h | h <;> cases line : next.precedingLineBreak <;>
    cases permitted : arrowName ctx next.kind <;>
      simp [declarationLead, vars, refScan hn, Doc.eval, tok, hs, h, line, permitted,
        namedDeclaration, declarationCheck, lookReply, Failure.speculate]

private theorem checkSpace (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal = .ok next)
    (hk : word.kind = .kwModule ∨ word.kind = .kwNamespace) :
    lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationLead) =
      declarationCheck start (!next.precedingLineBreak &&
        (arrowName ctx next.kind || next.kind == .stringLiteral)) := by
  have vars := variableLeadMiss (r := r) (call := call) hs (by rcases hk with h | h <;> rw [h] <;> rfl)
  rcases hk with h | h <;> cases line : next.precedingLineBreak <;>
    cases permitted : arrowName ctx next.kind <;> by_cases literal : next.kind = .stringLiteral
  all_goals
    try rw [literal] at permitted
    simp [declarationLead, vars, refScan hn, Doc.eval, tok, hs, hn, h, line, permitted, literal,
      declarationCheck, lookReply, Failure.speculate]

private theorem checkGlobal (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal = .ok next) (hk : word.kind = .kwGlobal) :
    lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationLead) =
      declarationCheck start
        (next.kind == .leftBrace || next.kind == .identifier || next.kind == .kwExport) := by
  have vars := variableLeadMiss (r := r) (call := call) hs (by rw [hk]; rfl)
  by_cases left : next.kind = .leftBrace
  · simp [declarationLead, Doc.eval, tok, hs, hn, hk, left, declarationCheck, lookReply]
  by_cases id : next.kind = .identifier
  · simp [declarationLead, Doc.eval, tok, hs, hn, hk, id, declarationCheck, lookReply]
  by_cases ex : next.kind = .kwExport <;>
    simp [declarationLead, vars, Doc.eval, tok, hs, hn, hk, left, id, ex, declarationCheck, lookReply,
      Failure.speculate]

private theorem checkConst (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal = .ok next) (hk : word.kind = .kwConst) :
    lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationLead) =
      declarationCheck start true := by
  by_cases en : next.kind = .kwEnum <;>
    simp [declarationLead, variableLead, letLead, constLead, Form.negative, opt,
      Doc.eval, tok, hs, hn, hk, en, declarationCheck, lookReply, Failure.speculate]

theorem declarationTerminal_eq (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok word)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal = .ok next) :
    lookReply start (Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationLead) =
      declarationCheck start (declarationTerminal src ctx pos word next) := by
  unfold declarationTerminal
  split
  next h =>
    rcases h with hk | hk <;> simp [declarationLead, Doc.eval, tok, hs, hk, declarationCheck, lookReply]
  next h₁ =>
    split
    next h => exact checkNamed hs hn h
    next h₂ =>
      split
      next h =>
        have vars := variableLeadMiss (r := r) (call := call) hs (by rw [h]; rfl)
        cases hb : next.precedingLineBreak <;> by_cases ht : next.kind = .kwType <;>
          simp [declarationLead, vars, Doc.eval, tok, hs, hn, h, hb, ht, declarationCheck,
            lookReply, Failure.speculate]
      next h₃ =>
        split
        next h => rw [exportSelected hs h]; exact exportLook hn
        next h₄ =>
          split
          next h =>
            rcases h with hk | hk
            · simp [declarationLead, Doc.eval, tok, hs, hk, declarationCheck, lookReply]
            · exact checkConst hs hn hk
          next h₅ =>
            split
            next h => exact checkSpace hs hn h
            next h₆ =>
              split
              next h => exact checkGlobal hs hn h
              next h₇ =>
                split
                next h =>
                  have vars := variableLeadMiss (r := r) (call := call) hs (by rw [h]; rfl)
                  cases p : staticImportStart next <;>
                    simp [declarationLead, vars, Doc.eval, tok, hs, hn, h, p, declarationCheck,
                      lookReply, Failure.speculate]
                next h₈ =>
                  rw [not_or] at h₁ h₂ h₅ h₆
                  have eq : Doc.eval (owner := r) src.entry src.bytes call ctx pos declarationLead =
                      Doc.eval (owner := r) src.entry src.bytes call ctx pos variableLead := by
                    simp [declarationLead, tok, Doc.eval, hs, h₁.1, h₁.2, h₂.1, h₂.2, h₃, h₄,
                      h₅.1, h₅.2, h₆.1, h₆.2, h₇, h₈]
                  rw [eq, variableLeadLook hs]

end Spec.TypeScript.Full
