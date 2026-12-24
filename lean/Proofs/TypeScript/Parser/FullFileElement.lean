import Proofs.TypeScript.Parser.FullFileRelation
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file

open Spec.TypeScript

theorem mode_spec (k : FileKind) : k.mode ⦃ m => k.spec.mode = specMode m ⦄ := by
  cases k <;> rw [FileKind.mode, WP.spec_ok] <;> rfl

theorem ambient_eq (k : FileKind) : k.ambient = ok k.spec.ambient := by
  cases k <;> rfl

theorem request_eq (k : FileKind) (pos d : Usize) (retry : Bool) :
    request k pos d retry = ok ⟨pos, d,
      full.project ((if retry then Full.FilePass.reparse else .first).context k.spec)⟩ := by
  simp only [request, ambient_eq, full.Context.root, Std.bind_ok]
  cases k <;> cases retry <;> rfl

theorem at_token_eq {e : error.ParseError} {why : Initial.Failure} {t : token.Token}
    (syn : Syntax e why) :
    ∃ r, at_token e t.span.start = ok r ∧ Syntax r (Full.atToken (specToken t) why) := by
  cases e <;> simp only [Syntax] at syn <;> first | contradiction | (subst why; exact ⟨_, rfl, rfl⟩)

theorem at_token_spec {e : error.ParseError} {why : Initial.Failure} {t : token.Token}
    (syn : Syntax e why) :
    at_token e t.span.start ⦃ r => Syntax r (Full.atToken (specToken t) why) ⦄ := by
  obtain ⟨r, eq, ok⟩ := at_token_eq (t := t) syn
  rwa [eq, WP.spec_ok]

private theorem ordinary_failure {src : Source} {kind : Spec.TypeScript.FileKind}
    {pass : Full.FilePass} {pos d : Nat} {e : error.ParseError} {why : Initial.Failure}
    (hp : pos ≤ src.length) (syn : Syntax e why) (read : itemRun src d kind pass pos = .fail why) :
    Full.elementReply src kind pass pos = .fail why := by
  apply Full.completedElement (pass := pass) hp read
  cases e <;> simp only [Syntax] at syn <;> first | contradiction | (subst why; simp)

theorem element_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (kind : Spec.TypeScript.FileKind) (pass : Full.FilePass)
    (hm : kind.mode = specMode s.mode) (hc : q.context = full.project (pass.context kind))
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (hp : q.pos.val ≤ (specSource src).length) :
    element src s q ⦃ r t => ElementPost (specSource src) s q kind pass r t ⦄ := by
  have mode := (Full.FilePass.context_mode kind pass).trans hm
  simp only [element, trace.Trace.checkpoint, Std.bind_ok]
  step with driver.probe_complete_spec src s q (.Node .StatementListItem)
    (pass.context kind) mode hc h h32 as ⟨r, t, result⟩
  change dispatch.CompletePost (dispatch.NodeValue (specSource src)) s r t
    (itemRun (specSource src) q.depth.val kind pass q.pos.val) at result
  obtain ⟨answer, rfl, ext, post⟩ := result
  cases answer with
  | Err e =>
    simp only [dispatch.liftParsed]
    apply WP.spec_bind (trace.Trace.rollback h ext.2.1 ext.2.2.2)
    rintro log ⟨valid, _, tokens⟩
    rw [WP.spec_ok]
    refine ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, ?_⟩
    cases e with
    | TooLarge => exact .inl (.capacity t ext.2.1 post)
    | Exhausted => exact .inl (.exhausted (kind := kind) (pass := pass) hp post)
    | Miss =>
      have syn : Syntax .Miss .miss := rfl
      exact .inr ⟨.Miss, .miss, rfl, syn, ordinary_failure hp syn post.2⟩
    | SyntaxError atPos =>
      have syn : Syntax (.SyntaxError atPos) (.syntaxError atPos.val) := rfl
      exact .inr ⟨_, _, rfl, syn, ordinary_failure hp syn post⟩
    | Lexical e =>
      have syn : Syntax (.Lexical e) (.lexical (specLexError e)) := rfl
      exact .inr ⟨_, _, rfl, syn, ordinary_failure hp syn post⟩
  | Ok x =>
    obtain ⟨v, stop, tr, read, ⟨item, rfl, rel⟩, tokens⟩ := post
    have hit := Full.completedElement (pass := pass) hp read (by simp)
    simp only [dispatch.liftParsed, WP.spec_ok]
    exact ⟨ext, ⟨q.pos.val, stop, pass, v, tr, hp, hit⟩, rfl, rfl, rel, tokens⟩

end seedbed_typescript.parser.full.file
