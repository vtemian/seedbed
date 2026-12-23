import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Lexical.Trace
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d stop : Nat} {importing : Bool}
  {tr : Derivation} {r : Rule}

def fromString (src : Source) (pos : Nat) (mode : Mode) : Bool :=
  match scan src pos .normal mode with
  | .error _ => false
  | .ok first =>
    if first.kind = .kwFrom then
      match scan src first.span.stop .normal mode with
      | .error _ => false
      | .ok second => second.kind == .stringLiteral
    else false

def namedMember {r : Rule} (importing : Bool) : Body r Node :=
  .map Prod.snd (.seq (.negative (.seq (tok .kwFrom) (tok .stringLiteral)))
    (if importing then .ref .import_specifier else .ref .export_specifier))

def namedEntryReply (src : Source) (ctx : Context) (pos d : Nat) (importing : Bool) : Reply Node :=
  if fromString src pos ctx.mode then .fail .miss
  else if importing then run grammar src d .import_specifier ctx pos
  else run grammar src d .export_specifier ctx pos

private theorem eval_fromGuard :
    eval (owner := r) src (run grammar src d) ctx pos
      (.negative (.seq (tok .kwFrom) (tok .stringLiteral))) =
      if fromString src pos ctx.mode then .fail .miss else .hit () pos {} := by
  rw [eval_negative, fromString]
  simp only [tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok first =>
    by_cases hk : first.kind = .kwFrom
    · have he : first.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      cases scan src first.span.stop .normal ctx.mode with
      | error => rfl
      | ok second =>
        by_cases ht : second.kind = .stringLiteral
        · simp [ht, negativeReply]
        · simp [ht, negativeReply]
    · simp [hk, negativeReply]

theorem eval_namedEntry :
    eval src (run grammar src d) ctx pos (namedMember (r := r) importing) =
      namedEntryReply src ctx pos d importing := by
  rw [namedMember, eval, eval, eval_fromGuard, namedEntryReply]
  cases fromString src pos ctx.mode with
  | true => rfl
  | false =>
    cases importing <;> simp only [Bool.false_eq_true, ↓reduceIte, eval_ref]
    · cases run grammar src d .export_specifier ctx pos <;> rfl
    · cases run grammar src d .import_specifier ctx pos <;> rfl

theorem namedEntry_progress {value : Node} (hp : pos ≤ src.length)
    (hit : namedEntryReply src ctx pos d importing = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold namedEntryReply at hit
  split at hit
  · contradiction
  split at hit
  · exact Ranks.run_progress grammar_checked (r := .import_specifier) rfl hp hit
  · exact Ranks.run_progress grammar_checked (r := .export_specifier) rfl hp hit

def namedCommaToken (src : Source) (ctx : Context) (pos : Nat) : Reply Token :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .comma then .hit t t.span.stop {tokens := [t]}
    else .fail .miss

def namedCommaReply (src : Source) (ctx : Context) (pos : Nat) : Reply Nat :=
  match namedCommaToken src ctx pos with
  | .fail reason => .fail reason
  | .hit _ next first => .hit next next first

theorem eval_namedCommaToken :
    eval (owner := r) src (run grammar src d) ctx pos (tok .comma) =
      namedCommaToken src ctx pos := by
  rw [tok, eval, namedCommaToken]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t => by_cases hk : t.kind = .comma <;> simp [hk]

theorem namedCommaToken_progress {t : Token}
    (hit : namedCommaToken src ctx pos = .hit t stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold namedCommaToken at hit
  split at hit
  · contradiction
  next comma hs =>
    split at hit
    next hk =>
      have he : comma.kind ≠ .eof := by rw [hk]; decide
      cases hit
      exact scan_progress hs he
    · contradiction

theorem namedCommaReply_progress {q : Nat}
    (hit : namedCommaReply src ctx pos = .hit q stop tr) :
    q = stop ∧ pos < stop ∧ stop ≤ src.length := by
  unfold namedCommaReply at hit
  split at hit
  · contradiction
  next t next first hc =>
    cases hit
    exact ⟨rfl, namedCommaToken_progress hc⟩

end Spec.TypeScript.Full
