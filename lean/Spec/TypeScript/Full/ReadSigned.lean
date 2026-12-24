import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.SignedEval

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_moduleKeyword {r : Rule} (k : TokenKind) (hn : k ≠ .eof) :
    Doc.eval src.entry src.bytes call ctx pos (moduleKeyword (r := r) k) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = k then
          if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
            .fail (.syntaxError t.span.start)
          else .hit t t.span.stop { tokens := [t] }
        else .fail (.syntaxError t.span.start) := by
  rw [moduleKeyword, Doc.eval, Doc.eval, signatureDelimiter, Doc.eval, Doc.eval]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = k
    · have hb : (t.kind == k) = true := by simp [hk]
      simp only [hb, ↓reduceIte, eval_typeKeyword (src := src) k hn, hs, ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;> rfl
    · simp [hk]

def signedTailReply (src : Input) (ctx : Context) (pos : Nat) (owner : Rule)
    (label : String) (sign : Token) (required : TokenKind) (value : Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes sign.span.stop .normal with
  | .error e => .fail (.lexical e)
  | .ok next =>
    if next.kind = required then
      if !ctx.flags.typeProbe && (next.flags.fixed || next.flags.braced) then
        .fail (.syntaxError next.span.start)
      else .hit value next.span.stop ⟨[sign, next], [⟨owner, label, pos, next.span.stop⟩]⟩
    else .fail (.syntaxError next.span.start)

def modifierReply (src : Input) (ctx : Context) (pos : Nat) (readonly : Bool) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = modifierRequired readonly then
      if readonly && (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) then
        .fail (.syntaxError t.span.start)
      else
        let value := if readonly then Node.inContext ctx t.span .readonlyKeyword .nil
          else Node.inContext ctx t.span .questionToken .nil
        let label := if readonly then "readonly" else "question"
        .hit value t.span.stop ⟨[t], [⟨modifierRule readonly, label, pos, t.span.stop⟩]⟩
    else if t.kind = .plus then
      signedTailReply src ctx pos (modifierRule readonly) "plus" t (modifierRequired readonly)
        (Node.inContext ctx t.span .plusToken .nil)
    else if t.kind = .minus then
      signedTailReply src ctx pos (modifierRule readonly) "minus" t (modifierRequired readonly)
        (Node.inContext ctx t.span .minusToken .nil)
    else .fail .miss

theorem eval_signedModifier {r : Rule} {label : Alternative r} {sign required : TokenKind}
    {kind : Kind} {fields : Fields Node kind.layout} {t : Token}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (ha : enabled r label ctx = true)
    (hne : sign ≠ .eof) (hn : required ≠ .eof) :
    Doc.eval src.entry src.bytes call ctx pos (signedModifier label sign required kind fields) =
      if t.kind = sign then
        signedTailReply src ctx pos r label.val t required (Node.inContext ctx t.span kind fields)
      else .fail .miss := by
  rw [signedModifier, Doc.eval_tag, ite_eq_left ha, Doc.eval_mapWithContext, Doc.eval, tok, Doc.eval, hs]
  by_cases hk : t.kind = sign
  · have he : t.kind ≠ .eof := fun h => hne (hk.symm.trans h)
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [Doc.eval_cut, show expectedTypeKeyword (r := r) required = moduleKeyword required by rfl,
      eval_moduleKeyword (src := src) required hn, signedTailReply]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => rfl
    | ok next =>
      by_cases hw : next.kind = required
      · simp only [ite_eq_left hw]
        cases (!ctx.flags.typeProbe && (next.flags.fixed || next.flags.braced)) <;> rfl
      · simp only [ite_eq_right hw]
        rfl
  · simp [hk, markReply]

private theorem signed_retry (answer : Reply Node) : choiceReply answer (.fail .miss) = answer := by
  cases answer with
  | hit => rfl
  | fail reason => cases reason <;> rfl

private theorem eval_signedPair {r : Rule} {plus minus : Alternative r} {required : TokenKind}
    {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hn : required ≠ .eof)
    (hp : enabled r plus ctx = true) (hm : enabled r minus ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (.choice (signedModifier plus .plus required .plusToken .nil)
      (signedModifier minus .minus required .minusToken .nil)) =
      if t.kind = .plus then
        signedTailReply src ctx pos r plus.val t required (Node.inContext ctx t.span .plusToken .nil)
      else if t.kind = .minus then
        signedTailReply src ctx pos r minus.val t required (Node.inContext ctx t.span .minusToken .nil)
      else .fail .miss := by
  rw [Doc.eval_choice,
    eval_signedModifier (src := src) (sign := .plus) (kind := .plusToken) (fields := .nil) hs hp (by decide) hn,
    eval_signedModifier (src := src) (sign := .minus) (kind := .minusToken) (fields := .nil) hs hm (by decide) hn]
  by_cases hk : t.kind = .plus
  · simp [hk, signed_retry]
  · simp only [ite_eq_right hk]
    rfl

theorem run_readonly_modifier (d : Nat) :
    Read.run grammar src (d + 1) .readonly_modifier ctx pos = modifierReply src ctx pos true := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos readonlyModifier = _
  rw [readonlyModifier, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext,
    eval_typeKeyword (src := src) .kwReadonly (by decide), modifierReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwReadonly
    · simp only [modifierRequired, ↓reduceIte, ite_eq_left hk, Bool.true_and]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;> rfl
    · simp only [modifierRequired, ↓reduceIte, ite_eq_right hk]
      exact eval_signedPair (src := src) (call := Read.run grammar src d) (r := .readonly_modifier)
        (plus := ⟨"plus", by decide⟩) (minus := ⟨"minus", by decide⟩)
        (required := .kwReadonly) hs (by decide) rfl rfl

theorem run_optional_modifier (d : Nat) :
    Read.run grammar src (d + 1) .optional_modifier ctx pos = modifierReply src ctx pos false := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos optionalModifier = _
  rw [optionalModifier, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext,
    tok, Doc.eval, modifierReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .question
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [modifierRequired, Bool.false_eq_true, ↓reduceIte,
        ite_eq_left (And.intro hk he), ite_eq_left hk]
      rfl
    · simp only [modifierRequired, Bool.false_eq_true, ↓reduceIte, hk, false_and]
      exact eval_signedPair (src := src) (call := Read.run grammar src d) (r := .optional_modifier)
        (plus := ⟨"plus", by decide⟩) (minus := ⟨"minus", by decide⟩)
        (required := .question) hs (by decide) rfl rfl

end Spec.TypeScript.Full.Read
