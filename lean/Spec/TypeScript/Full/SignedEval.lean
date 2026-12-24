import Spec.TypeScript.Full.MappedPartsEval
import Spec.TypeScript.Full.NamespaceWordEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

def modifierRule (readonly : Bool) : Rule :=
  if readonly then .readonly_modifier else .optional_modifier

def modifierRequired (readonly : Bool) : TokenKind :=
  if readonly then .kwReadonly else .question

def signedTailReply (src : Source) (ctx : Context) (pos : Nat) (owner : Rule)
    (label : String) (sign : Token) (required : TokenKind) (value : Node) : Reply Node :=
  match scan src sign.span.stop .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok next =>
    if next.kind = required then
      if !ctx.flags.typeProbe && (next.flags.fixed || next.flags.braced) then
        .fail (.syntaxError next.span.start)
      else .hit value next.span.stop ⟨[sign, next], [⟨owner, label, pos, next.span.stop⟩]⟩
    else .fail (.syntaxError next.span.start)

def modifierReply (src : Source) (ctx : Context) (pos : Nat) (readonly : Bool) : Reply Node :=
  match scan src pos .normal ctx.mode with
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
    (hs : scan src pos .normal ctx.mode = .ok t) (ha : enabled r label ctx = true)
    (hne : sign ≠ .eof) (hn : required ≠ .eof) :
    eval src call ctx pos (signedModifier label sign required kind fields) =
      if t.kind = sign then
        signedTailReply src ctx pos r label.val t required (Node.inContext ctx t.span kind fields)
      else .fail .miss := by
  rw [signedModifier, eval_tag, ite_eq_left ha, eval_mapWithContext, eval, tok, eval, hs]
  by_cases hk : t.kind = sign
  · have he : t.kind ≠ .eof := fun h => hne (hk.symm.trans h)
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [eval_cut, show expectedTypeKeyword (r := r) required = moduleKeyword required by rfl,
      eval_moduleKeyword required hn, signedTailReply]
    cases scan src t.span.stop .normal ctx.mode with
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
    {t : Token} (hs : scan src pos .normal ctx.mode = .ok t) (hn : required ≠ .eof)
    (hp : enabled r plus ctx = true) (hm : enabled r minus ctx = true) :
    eval src call ctx pos (.choice (signedModifier plus .plus required .plusToken .nil)
      (signedModifier minus .minus required .minusToken .nil)) =
      if t.kind = .plus then
        signedTailReply src ctx pos r plus.val t required (Node.inContext ctx t.span .plusToken .nil)
      else if t.kind = .minus then
        signedTailReply src ctx pos r minus.val t required (Node.inContext ctx t.span .minusToken .nil)
      else .fail .miss := by
  rw [eval_choice,
    eval_signedModifier (sign := .plus) (kind := .plusToken) (fields := .nil) hs hp (by decide) hn,
    eval_signedModifier (sign := .minus) (kind := .minusToken) (fields := .nil) hs hm (by decide) hn]
  by_cases hk : t.kind = .plus
  · simp [hk, signed_retry]
  · simp only [ite_eq_right hk]
    rfl

theorem run_readonly_modifier (d : Nat) :
    run grammar src (d + 1) .readonly_modifier ctx pos = modifierReply src ctx pos true := by
  change eval src (run grammar src d) ctx pos readonlyModifier = _
  rw [readonlyModifier, eval_choice, eval_tag, ite_eq_left (by rfl), eval_mapWithContext,
    eval_typeKeyword .kwReadonly (by decide), modifierReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwReadonly
    · simp only [modifierRequired, ↓reduceIte, ite_eq_left hk, Bool.true_and]
      cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;> rfl
    · simp only [modifierRequired, ↓reduceIte, ite_eq_right hk]
      exact eval_signedPair (call := run grammar src d) (r := .readonly_modifier)
        (plus := ⟨"plus", by decide⟩) (minus := ⟨"minus", by decide⟩)
        (required := .kwReadonly) hs (by decide) rfl rfl

theorem run_optional_modifier (d : Nat) :
    run grammar src (d + 1) .optional_modifier ctx pos = modifierReply src ctx pos false := by
  change eval src (run grammar src d) ctx pos optionalModifier = _
  rw [optionalModifier, eval_choice, eval_tag, ite_eq_left (by rfl), eval_mapWithContext,
    tok, eval, modifierReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .question
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [modifierRequired, Bool.false_eq_true, ↓reduceIte,
        ite_eq_left (And.intro hk he), ite_eq_left hk]
      rfl
    · simp only [modifierRequired, Bool.false_eq_true, ↓reduceIte, hk, false_and]
      exact eval_signedPair (call := run grammar src d) (r := .optional_modifier)
        (plus := ⟨"plus", by decide⟩) (minus := ⟨"minus", by decide⟩)
        (required := .question) hs (by decide) rfl rfl

end Spec.TypeScript.Full
