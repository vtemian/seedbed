import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ReadCombinators
import Spec.TypeScript.Full.NamedEntryRun

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d stop : Nat} {importing : Bool}
  {tr : Derivation} {r : Rule}

def fromString (src : Input) (pos : Nat) (mode : Mode) : Bool :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok first =>
    if first.kind = .kwFrom then
      match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes first.span.stop .normal with
      | .error _ => false
      | .ok second => second.kind == .stringLiteral
    else false

def namedEntryReply (src : Input) (ctx : Context) (pos d : Nat) (importing : Bool) : Reply Node :=
  if fromString src pos ctx.mode then .fail .miss
  else if importing then Read.run grammar src d .import_specifier ctx pos
  else Read.run grammar src d .export_specifier ctx pos

private theorem eval_fromGuard :
    Doc.eval (owner := r) src.entry src.bytes (Read.run grammar src d) ctx pos
      (.negative (.seq (tok .kwFrom) (tok .stringLiteral))) =
      if fromString src pos ctx.mode then .fail .miss else .hit () pos {} := by
  rw [Doc.eval_negative, fromString]
  simp only [tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok first =>
    by_cases hk : first.kind = .kwFrom
    · have he : first.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal with
      | error => rfl
      | ok second =>
        by_cases ht : second.kind = .stringLiteral
        · simp [ht, negativeReply]
        · simp [ht, negativeReply]
    · simp [hk, negativeReply]

theorem eval_namedEntry :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (namedMember (r := r) importing) =
      namedEntryReply src ctx pos d importing := by
  rw [namedMember, Doc.eval, Doc.eval, eval_fromGuard (src := src), namedEntryReply]
  cases fromString src pos ctx.mode with
  | true => rfl
  | false =>
    cases importing <;> simp only [Bool.false_eq_true, ↓reduceIte, Doc.eval_ref]
    · cases Read.run grammar src d .export_specifier ctx pos <;> rfl
    · cases Read.run grammar src d .import_specifier ctx pos <;> rfl

theorem namedEntry_progress {value : Node} (hp : pos ≤ src.length)
    (hit : namedEntryReply src ctx pos d importing = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold namedEntryReply at hit
  split at hit
  · contradiction
  split at hit
  · exact Read.run_progress grammar_checked (r := .import_specifier) rfl hp hit
  · exact Read.run_progress grammar_checked (r := .export_specifier) rfl hp hit

def namedCommaToken (src : Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .comma then .hit t t.span.stop {tokens := [t]}
    else .fail .miss

def namedCommaReply (src : Input) (ctx : Context) (pos : Nat) : Reply Nat :=
  match namedCommaToken src ctx pos with
  | .fail reason => .fail reason
  | .hit _ next first => .hit next next first

theorem eval_namedCommaToken :
    Doc.eval (owner := r) src.entry src.bytes (Read.run grammar src d) ctx pos (tok .comma) =
      namedCommaToken src ctx pos := by
  rw [tok, Doc.eval, namedCommaToken]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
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
      exact scan_progress (src := src) (mode := ctx.mode) (pos := pos) (goal := .normal) hs he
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

theorem namedCommaReply_none (bytes : Source) (ctx : Context) (p : Nat) :
    namedCommaReply ⟨bytes, none, .typescript⟩ ctx p = Full.namedCommaReply bytes ctx p := by
  simp only [namedCommaReply, namedCommaToken, Full.namedCommaReply, Full.namedCommaToken,
    Doc.scan_plain]
  rfl

end Spec.TypeScript.Full.Read
