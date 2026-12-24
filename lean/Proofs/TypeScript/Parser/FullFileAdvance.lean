import Proofs.TypeScript.Parser.FullFileAcc
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file

open Spec.TypeScript

variable {src : Source} {k : FileKind} {s : full.Parser} {c : Cursor}
  {xs : List FirstElement} {doneRows : Full.FirstRows src k.spec}
  {prior : Option Initial.Failure} {d : Nat}

theorem failure_limit {p : Option error.ParseError} {err : dispatch.StageError} {offset : Usize}
    (limited : Limit src d err) : failure p err offset = ok err := by
  cases err with
  | Pending target => exact False.elim (limited.no_pending target rfl)
  | Parse => simp only [failure, limited.ineligible, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem Acc.report (a : Acc src k s c xs doneRows prior)
    {e : error.ParseError} {why : Initial.Failure} (syn : Syntax e why)
    (read : Full.firstPass src k.spec c.pos.val a.bound = .error why) :
    FirstResult src k d (.Err (.Parse (c.prior.getD e))) := by
  have original := a.original
  rw [read, Full.firstAppend] at original
  have saved := a.saved
  refine Or.inr ⟨_, prior.getD why, rfl, ?_, ?_⟩
  · cases h : c.prior <;> rw [h] at saved <;> cases prior <;> simp only [Saved] at saved <;>
      first | exact syn | exact saved
  · rw [a.utf8]
    exact original

theorem Acc.lexical (a : Acc src k s c xs doneRows prior)
    {e : error.LexError} (scan : Initial.scan src c.pos.val .normal k.spec.mode = .error (specLexError e)) :
    failure c.prior (.Parse (.Lexical e)) c.pos ⦃ r => FirstResult src k d (.Err r) ⦄ := by
  have reported := a.report (d := d) (e := .Lexical e) rfl (Full.firstPass_scan_error scan)
  cases h : c.prior <;> rw [h] at reported <;>
    simp only [failure, retryable, at_token, Std.bind_ok, ↓reduceIte, WP.spec_ok] <;> exact reported

theorem Acc.failed (a : Acc src k s c xs doneRows prior)
    {word : token.Token} (scan : Initial.scan src c.pos.val .normal k.spec.mode = .ok (specToken word))
    (more : (specToken word).kind ≠ .eof)
    {e : error.ParseError} {why : Initial.Failure} (syn : Syntax e why)
    (read : Full.firstElement k.spec c.pos.val a.bound = .error why) :
    failure c.prior (.Parse e) word.span.start ⦃ r => FirstResult src k d (.Err r) ⦄ := by
  obtain ⟨r, eq, normalized⟩ := at_token_eq (t := word) syn
  have reported := a.report (d := d) normalized (Full.firstPass_error scan more read)
  cases h : c.prior <;> rw [h] at reported <;>
    simp only [failure, syn.eligible.1, Std.bind_ok, ↓reduceIte, eq, WP.spec_ok] <;> exact reported

theorem advance_spec (src : Slice U8) (s : full.Parser) (k : FileKind) (depth : Usize)
    (c : Cursor) (xs : alloc.vec.Vec FirstElement) {rows : Full.FirstRows (specSource src) k.spec}
    {prior : Option Initial.Failure}
    (a : Acc (specSource src) k s c xs.val rows prior) (h32 : U32.max < Usize.max) :
    advance src s k depth c ⦃ r t => AdvancePost (specSource src) k depth.val c xs r t ⦄ := by
  rw [advance]
  apply WP.spec_bind (scanner.scan_correct src c.pos .Normal s.mode)
  intro head scan
  simp only [specGoal, ← a.mode] at scan
  cases head with
  | Err err =>
    apply WP.spec_bind (a.lexical (d := depth.val) (e := err) scan.symm)
    intro r reported
    rw [WP.spec_ok]
    exact reported
  | Ok word =>
    have peek : Initial.scan (specSource src) c.pos.val .normal k.spec.mode = .ok (specToken word) :=
      scan.symm
    simp only [kind_eq, Std.bind_ok, decide_eq_true_eq,
      show specTokenKind word.kind = (specToken word).kind by rfl,
      show specTokenKind .Eof = .eof by rfl]
    by_cases last : (specToken word).kind = .eof
    · simp only [ite_eq_left last]
      step with trace.Trace.push_entries s.log word a.log as ⟨r, log, push⟩
      rcases push with ⟨rfl, rfl, large⟩ | ⟨rfl, valid, _, tokens⟩
      · erw [WP.spec_ok]
        have size : Usize.max ≤ s.log.slots.val.length := by rw [← large]; exact a.log
        exact Or.inl (.capacity s a.log (.inr size))
      erw [WP.spec_ok]
      exact a.finish (d := depth.val) peek last log valid tokens
    simp only [ite_eq_right last, trace.Trace.checkpoint, Std.bind_ok]
    step with first_spec src s k c.pos depth a.mode a.log h32 a.bound as ⟨r, t, answer⟩
    cases r with
    | Err err =>
      rcases answer with limit | ⟨e, why, rfl, syn, failed⟩
      · simp only [failure_limit limit, Std.bind_ok]
        erw [WP.spec_ok]
        exact Or.inl limit
      apply WP.spec_bind (a.failed (d := depth.val) peek last syn failed)
      intro result reported
      rw [WP.spec_ok]
      exact reported
    | Ok pair =>
      obtain ⟨item, diag⟩ := pair
      obtain ⟨ext, entry, read, rel, saved, seen⟩ := answer
      apply WP.spec_bind (trace.Trace.close_spec (entry := entry.val.item) ext.2.1 a.clean seen)
      rintro log ⟨valid, _, clean, written⟩
      let u := { t with log }
      have ext' : full.Extends s u := ⟨ext.1, valid, ext.2.2.1, written.isPrefix⟩
      have rel' : full.NodeRel (specSource src) u item entry.val.item.node entry.val.item.stop := rel
      simp only [trace.Trace.checkpoint, Std.bind_ok]
      apply WP.spec_bind (remember_spec word a.saved saved)
      intro prior hp
      rw [WP.spec_ok]
      exact a.extend (d := depth.val) ext' peek last read rel' saved written clean hp

end seedbed_typescript.parser.full.file
