import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeAheadRun
import Spec.TypeScript.Full.TypeCloseRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def jsdocLead (src : Read.Input) (ctx : Context) (t : Token) : Bool :=
  if t.kind = .leftParen then typeAheadAt src ctx t
  else parameterOrTypeLead ctx t.kind ||
    (t.kind == .minus && numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop))

def jsdocParameterFinish (ctx : Context) (pos : Nat) (label : String)
    (name : Option Node) (seen : List Token) (child : Reply Node) : Reply Node :=
  match child with
  | .fail why => .fail why
  | .hit ty stop tr => .hit (Node.jsdocParameter ctx name ty) stop
      ⟨seen ++ tr.tokens, ⟨.jsdoc_parameter, label, pos, stop⟩ :: tr.marks⟩

def jsdocNamedReply (src : Read.Input) (ctx : Context) (pos : Nat) (label : String)
    (t : Token) (read : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | .error e => .fail (.lexical e)
  | .ok colon =>
    if colon.kind = .colon then
      jsdocParameterFinish ctx pos label (some (Node.inContext ctx t.span .identifier (.derived .nil)))
        [t, colon] (cutReply t.span.stop (read colon.span.stop))
    else .fail (.syntaxError colon.span.start)

def jsdocParameterReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwThis ∨ t.kind = .kwNew then
      jsdocNamedReply src ctx pos (if t.kind = .kwThis then "this" else "new") t read
    else if jsdocLead src ctx t then jsdocParameterFinish ctx pos "unnamed" none [] (read pos)
    else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos : Nat} {call : Call Value}
  {t : Token} {extra : Rule → Bool}

theorem eval_jsdocParameterStart (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos jsdocParameterStart =
      if jsdocLead src ctx t then .hit () pos {} else .fail .miss := by
  rw [jsdocParameterStart, Doc.eval_choice, jsdocLead]
  by_cases hp : t.kind = .leftParen
  · have no : parameterOrTypeLead ctx .leftParen = false := by
      simp [parameterOrTypeLead, typeArgumentLead,
        show NameRole.ordinary.accepts .leftParen = false by decide +kernel]
    rw [groupedTypeStart_result (src := src) hs hp, ite_eq_left hp, typeAheadAt, ite_eq_left hp]
    cases groupedLeadAt src ctx t.span.stop (src.bytes.length - t.span.stop + 1) <;>
      simp [choiceReply, Doc.eval, signedTypeStart, tok, hs, hp, no, Failure.speculate]
  have hg : Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := .jsdoc_parameter)) = .fail .miss := by
    simp [groupedTypeStart, Doc.eval, tok, hs, hp, Failure.speculate]
  rw [hg, ite_eq_right hp]
  by_cases hm : t.kind = .minus
  · cases hn : numberAhead src.bytes (Doc.Reader.probe ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop) <;>
      cases hl : parameterOrTypeLead ctx .minus <;>
        simp [choiceReply, signedTypeStart, Doc.eval, tok, hs, hm, hn, hl] <;> rfl
  cases hl : parameterOrTypeLead ctx t.kind <;>
    simp [choiceReply, signedTypeStart, Doc.eval, tok, hs, hm, hl] <;> rfl

private theorem named (label : Alternative .jsdoc_parameter) (kind : TokenKind)
    (active : enabled .jsdoc_parameter label ctx = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = kind) (ne : kind ≠ .eof) (rest : Reply Node) :
    choiceReply (Doc.eval src.entry src.bytes call ctx pos (jsdocNamed label kind)) rest =
      jsdocNamedReply src ctx pos label.val t (call .jsdoc_parameter_type ctx) := by
  rw [jsdocNamed, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, Doc.eval, tok,
    Doc.eval, hs]
  have he : t.kind ≠ .eof := fun h => ne (hk.symm.trans h)
  simp only [ite_eq_left (And.intro hk he)]
  rw [Doc.eval, Doc.eval, eval_requiredRight (src := src) (kind := .colon) (by decide),
    jsdocNamedReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error => rfl
  | ok colon =>
    by_cases hc : colon.kind = .colon
    · simp only [ite_eq_left hc, Doc.eval_ref]
      cases call .jsdoc_parameter_type ctx colon.span.stop with
      | fail why => cases why <;> rfl
      | hit => rfl
    simp only [ite_eq_right hc]
    rfl

private theorem named_miss (label : Alternative .jsdoc_parameter) (kind : TokenKind)
    (active : enabled .jsdoc_parameter label ctx = true)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hk : t.kind ≠ kind) :
    Doc.eval src.entry src.bytes call ctx pos (jsdocNamed label kind) = .fail .miss := by
  simp [jsdocNamed, Form.mapWithContext, Doc.eval, tok, hs, hk, active]

theorem eval_jsdocParameter :
    Doc.eval src.entry src.bytes call ctx pos jsdocParameter =
      jsdocParameterReply src ctx pos (call .jsdoc_parameter_type ctx) := by
  rw [jsdocParameter, Doc.eval_choice, jsdocParameterReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [jsdocNamed, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval,
      tok, Doc.eval, hs]
    rfl
  | ok t =>
    dsimp only
    by_cases ht : t.kind = .kwThis
    · have chosen : t.kind = .kwThis ∨ t.kind = .kwNew := Or.inl ht
      rw [ite_eq_left chosen, ite_eq_left ht]
      exact named (src := src) ⟨"this", by decide⟩ .kwThis rfl hs ht (by decide) _
    rw [named_miss (src := src) ⟨"this", by decide⟩ .kwThis rfl hs ht, Doc.eval_choice]
    by_cases hn : t.kind = .kwNew
    · have chosen : t.kind = .kwThis ∨ t.kind = .kwNew := Or.inr hn
      rw [ite_eq_left chosen, ite_eq_right ht]
      exact named (src := src) ⟨"new", by decide⟩ .kwNew rfl hs hn (by decide) _
    rw [named_miss (src := src) ⟨"new", by decide⟩ .kwNew rfl hs hn, Doc.eval_tag,
      ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, eval_jsdocParameterStart (src := src) hs]
    cases jsdocLead src ctx t <;>
      cases hc : call .jsdoc_parameter_type ctx pos <;>
      simp [hc, ht, hn, Doc.eval_ref, choiceReply, markReply, jsdocParameterFinish, Derivation.append]

theorem run_incremental_jsdoc_parameter (d : Nat) (on : extra .jsdoc_parameter = true) :
    Read.run (incremental extra) src (d + 1) .jsdoc_parameter ctx pos =
      jsdocParameterReply src ctx pos (Read.run (incremental extra) src d .jsdoc_parameter_type ctx) := by
  rw [Read.incremental_step (body := jsdocParameter) on rfl (by decide), Read.eval]
  exact eval_jsdocParameter (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
