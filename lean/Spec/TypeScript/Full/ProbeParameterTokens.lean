import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ParameterRun

namespace Spec.TypeScript.Full

open Initial

abbrev ProbeEntry := Option Node × Option Token

def probeParameterReserved (k : TokenKind) : Bool :=
  k == .kwConst || k == .kwDefault || k == .kwExport || k == .kwIn

def probeParameterStalled (k : TokenKind) : Bool :=
  k == .less || stalledParameterKinds.contains k

def probeParameterPrefix (t : Token) (groups : Reply (Items Node)) : Reply Unit :=
  match groups with
  | .fail .miss =>
    if probeParameterReserved t.kind then .hit () t.span.stop {tokens := [t]}
    else .fail .miss
  | .fail why => .fail why
  | .hit _ q tr => .hit () q tr

def probeOptionalToken (src : Read.Input) (ctx : Context) (pos : Nat) (kind : TokenKind) :
    Reply (Option Token) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = kind then .hit (some t) t.span.stop {tokens := [t]}
    else .hit none pos {}

def probeParameterComma (src : Read.Input) (ctx : Context) (item : Option Node) (pos : Nat) :
    Reply ProbeEntry :=
  match probeOptionalToken src ctx pos .comma with
  | .fail why => .fail why
  | .hit comma stop tr => .hit (item, comma) stop tr

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {t : Token}
  {extra : Rule → Bool}

theorem eval_probeOptionalToken {kind : TokenKind} (ne : kind ≠ .eof) :
    Doc.eval src.entry src.bytes call ctx pos (opt (r := .parameter_list) (tok kind)) =
      probeOptionalToken src ctx pos kind := by
  rw [Doc.eval_opt, tok, Doc.eval, probeOptionalToken]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok x =>
    by_cases h : x.kind = kind
    · simp [h, ne, optReply]
    · simp [h, optReply]

theorem probeOptionalToken_committed {kind : TokenKind} :
    probeOptionalToken src ctx pos kind ≠ .fail .miss := by
  unfold probeOptionalToken
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp
  | ok t => by_cases h : t.kind = kind <;> simp [h]

theorem probeParameterComma_committed {item : Option Node} :
    probeParameterComma src ctx item pos ≠ .fail .miss := by
  unfold probeParameterComma
  cases h : probeOptionalToken src ctx pos .comma with
  | hit => simp
  | fail why =>
    cases why <;> simp
    exact probeOptionalToken_committed h

private theorem eval_probeTokenChoice (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (ks : List TokenKind) (last : TokenKind) :
    Doc.eval (owner := .parameter_list) src.entry src.bytes call ctx pos
      (ks.foldr (fun kind rest => .choice (tok kind) rest) (tok last)) =
      if (t.kind ∈ ks ∨ t.kind = last) ∧ t.kind ≠ .eof then
        .hit t t.span.stop {tokens := [t]} else .fail .miss := by
  induction ks with
  | nil => simp [Doc.eval, tok, hs]
  | cons k ks ih =>
    rw [List.foldr_cons, Doc.eval_choice, ih, tok, Doc.eval, hs]
    by_cases eof : t.kind = .eof
    · simp [eof, choiceReply]
    by_cases hk : t.kind = k
    · have ne : k ≠ .eof := hk ▸ eof
      simp [hk, ne, choiceReply]
    · simp [hk, eof, choiceReply]

theorem eval_stalledParameter (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos stalledParameter =
      if probeParameterStalled t.kind then .hit t t.span.stop {tokens := [t]}
      else .fail .miss := by
  rw [stalledParameter, eval_probeTokenChoice (src := src) hs]
  by_cases eof : t.kind = .eof
  · simp [eof, probeParameterStalled, stalledParameterKinds]
  · simp [eof, probeParameterStalled, or_comm]

private theorem eval_probeReserved (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval (owner := .parameter_list) src.entry src.bytes call ctx pos
      (.choice (tok .kwConst) (.choice (tok .kwDefault) (.choice (tok .kwExport) (tok .kwIn)))) =
      if probeParameterReserved t.kind then .hit t t.span.stop {tokens := [t]}
      else .fail .miss := by
  refine (eval_probeTokenChoice (src := src) (call := call) hs [.kwConst, .kwDefault, .kwExport] .kwIn).trans ?_
  by_cases eof : t.kind = .eof
  · simp [eof, probeParameterReserved]
  · simp [eof, probeParameterReserved, or_assoc]

theorem eval_missingParameterPrefix (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos missingParameterPrefix =
      probeParameterPrefix t (modifierGroupsReply src d extra (ctx.enter .parameterModifiers) pos) := by
  unfold missingParameterPrefix
  dsimp only
  rw [Doc.eval_choice, Doc.eval, Doc.eval_within, eval_modifierGroups (src := src), Doc.eval, eval_probeReserved (src := src) hs]
  cases modifierGroupsReply src d extra (ctx.enter .parameterModifiers) pos with
  | hit => rfl
  | fail why =>
    cases why <;> try rfl
    rw [probeParameterPrefix]
    cases probeParameterReserved t.kind <;> rfl

end Spec.TypeScript.Full
