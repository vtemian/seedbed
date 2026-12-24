import Proofs.TypeScript.Parser.FullFileElement
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file

open Spec.TypeScript

def FirstPost (src : Source) (s : full.Parser) (kind : FileKind) (pos d : Usize)
    (hp : pos.val ≤ src.length)
    (r : core.result.Result (full.Parsed × Option error.ParseError) dispatch.StageError)
    (t : full.Parser) : Prop :=
  match r with
  | .Err err => Limit src d.val err ∨
      ∃ e why, err = .Parse e ∧ Syntax e why ∧ Full.firstElement kind.spec pos.val hp = .error why
  | .Ok pair => full.Extends s t ∧ ∃ x, Full.firstElement kind.spec pos.val hp = .ok x ∧
      full.NodeRel src t pair.1 x.val.item.node x.val.item.stop ∧ Saved pair.2 x.val.diagnostic ∧
      t.log.tokens.map specToken = s.log.tokens.map specToken ++ x.val.item.trace.tokens

theorem Syntax.eligible {e : error.ParseError} {why : Initial.Failure} (h : Syntax e why) :
    retryable e = ok true ∧ Full.retryable why = true := by
  cases e <;> simp only [Syntax] at h <;> first | contradiction | (subst why; exact ⟨rfl, rfl⟩)

theorem Limit.ineligible {src : Source} {depth : Nat} {e : error.ParseError}
    (h : Limit src depth (.Parse e)) : retryable e = ok false := by cases h <;> rfl

private theorem retry_spec (src : Slice U8) (s t : full.Parser) (kind : FileKind) (pos d : Usize)
    (reason : error.ParseError) (why : Initial.Failure)
    (mode : kind.spec.mode = specMode t.mode) (h32 : U32.max < Usize.max)
    (hp : pos.val ≤ (specSource src).length) (enabled : kind.spec.ambient = false)
    (ext : full.Extends s t) (tokens : t.log.tokens = s.log.tokens)
    (syn : Syntax reason why) (failed : Full.elementReply (specSource src) kind.spec .first pos.val =
      .fail why) :
    retry src t ⟨pos, d, full.project (Full.FilePass.reparse.context kind.spec)⟩ reason ⦃ r u =>
      FirstPost (specSource src) s kind pos d hp r u ⦄ := by
  rw [retry]
  let q : full.Request := ⟨pos, d, full.project (Full.FilePass.reparse.context kind.spec)⟩
  step with element_spec src t q kind.spec .reparse mode rfl ext.2.1 h32 hp as ⟨r, u, post⟩
  obtain ⟨more, answer⟩ := post
  cases r with
  | Err err =>
    rcases answer.2 with limit | ⟨e, why', rfl, second, fail⟩
    · cases err with
      | Pending target => exact False.elim (limit.no_pending target rfl)
      | Parse =>
        simp only [limit.ineligible, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        erw [WP.spec_ok]
        exact Or.inl limit
    simp only [second.eligible.1, Std.bind_ok, ↓reduceIte]
    erw [WP.spec_ok]
    exact Or.inr ⟨reason, why, rfl, syn, Full.firstElement_failed failed (.inr ⟨_, fail⟩)⟩
  | Ok item =>
    obtain ⟨e, start, pass, rel, seen⟩ := answer
    obtain ⟨entry, read, value, diag⟩ :=
      Full.firstElement_retried (hp := hp) failed enabled syn.eligible.2 start pass
    erw [WP.spec_ok]
    refine ⟨ext.trans more, entry, read, ?_, ?_, ?_⟩
    · rw [value]; exact rel
    · rw [diag]; exact syn
    · rw [value, ← tokens]; exact seen

theorem first_spec (src : Slice U8) (s : full.Parser) (kind : FileKind) (pos d : Usize)
    (mode : kind.spec.mode = specMode s.mode) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hp : pos.val ≤ (specSource src).length) :
    first src s kind pos d ⦃ r t => FirstPost (specSource src) s kind pos d hp r t ⦄ := by
  let q : full.Request := ⟨pos, d, full.project (Full.FilePass.first.context kind.spec)⟩
  simp only [first, request_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  step with element_spec src s q kind.spec .first mode rfl h h32 hp as ⟨r, t, post⟩
  obtain ⟨ext, answer⟩ := post
  cases r with
  | Err err =>
    obtain ⟨tokens, limit | ⟨e, why, rfl, syn, failed⟩⟩ := answer
    · cases err with
      | Pending target => exact False.elim (limit.no_pending target rfl)
      | Parse =>
        simp only [limit.ineligible, Std.bind_ok, Bool.not_false, ↓reduceIte]
        erw [WP.spec_ok]
        exact Or.inl limit
    simp only [syn.eligible.1, ambient_eq, Std.bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases active : kind.spec.ambient with
    | true =>
      erw [WP.spec_ok]
      exact Or.inr ⟨e, why, rfl, syn, Full.firstElement_failed failed (.inl active)⟩
    | false =>
      exact retry_spec src s t kind pos d e why (mode.trans (congrArg specMode ext.1.symm))
        h32 hp active ext tokens syn failed
  | Ok item =>
    obtain ⟨e, start, pass, rel, seen⟩ := answer
    obtain ⟨entry, read, value, diag⟩ := Full.firstElement_original (hp := hp) start pass
    erw [WP.spec_ok]
    refine ⟨ext, entry, read, ?_, ?_, ?_⟩
    · rw [value]; exact rel
    · rw [diag]; trivial
    · rw [value]; exact seen

end seedbed_typescript.parser.full.file
