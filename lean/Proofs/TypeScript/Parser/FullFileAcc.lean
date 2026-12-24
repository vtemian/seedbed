import Proofs.TypeScript.Parser.FullFileRetry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file

open Spec.TypeScript

structure Acc (src : Source) (k : FileKind) (s : full.Parser) (c : Cursor)
    (xs : List FirstElement) (doneRows : Full.FirstRows src k.spec)
    (prior : Option Initial.Failure) : Prop where
  utf8 : validateUtf8 src 0 = none
  mode : k.spec.mode = specMode s.mode
  log : s.log.Valid
  clean : s.log.Clean
  entries : Entries src s xs doneRows
  tokens : s.log.tokens.map specToken = doneRows.flatMap fun e => e.item.trace.tokens
  saved : Saved c.prior prior
  stop : c.pos.val = (doneRows.getLast?.map (·.item.stop)).getD 0
  count : xs.length ≤ c.pos.val
  bound : c.pos.val ≤ src.length
  original : Full.firstPass src k.spec 0 (Nat.zero_le _) =
    Full.firstAppend doneRows prior (Full.firstPass src k.spec c.pos.val bound)

def AdvancePost (src : Source) (k : FileKind) (depth : Nat) (c : Cursor)
    (xs : alloc.vec.Vec FirstElement) (r : core.result.Result Next dispatch.StageError)
    (s : full.Parser) : Prop :=
  match r with
  | .Err err => FirstResult src k depth (.Err err)
  | .Ok (.End span) => FirstResult src k depth (.Ok ⟨k, s, xs, c.pos, span⟩)
  | .Ok (.More x next) => c.pos.val < next.pos.val ∧ ∃ more prior,
      Acc src k s next (xs.val ++ [x]) more prior

variable {src : Source} {k : FileKind} {s t : full.Parser} {c : Cursor}
  {xs : alloc.vec.Vec FirstElement} {doneRows : Full.FirstRows src k.spec}
  {prior : Option Initial.Failure} {d : Nat}

theorem remember_spec {before current : Option error.ParseError} {b v : Option Initial.Failure}
    (token : token.Token) (h : Saved before b) (he : Saved current v) :
    remember before current token.span.start ⦃ r =>
      Saved r (b.or (v.map (Full.atToken (specToken token)))) ⦄ := by
  cases before <;> cases b <;> simp only [Saved] at h
  · cases current <;> cases v <;> simp only [Saved] at he
    · rw [remember, WP.spec_ok]; trivial
    · rw [remember]
      apply WP.spec_bind (at_token_spec (t := token) he)
      intro x rel
      rw [WP.spec_ok]
      exact rel
  rw [remember, WP.spec_ok]
  exact h

theorem Acc.finish (a : Acc src k s c xs.val doneRows prior)
    {x : token.Token} (scan : Initial.scan src c.pos.val .normal k.spec.mode = .ok (specToken x))
    (endOfFile : (specToken x).kind = .eof)
    (log : trace.Trace) (valid : log.Valid)
    (seen : log.entries = s.log.entries ++ [trace.blank x]) :
    AdvancePost src k d c xs (.Ok (.End x.span)) { s with log } := by
  have original := a.original
  rw [Full.firstPass_eof scan endOfFile, Full.firstAppend, List.append_nil] at original
  have ext : full.Extends s { s with log } := ⟨rfl, valid, by simp, ⟨_, seen.symm⟩⟩
  refine ⟨rfl, doneRows, a.utf8, original, a.mode, valid, a.entries.grow ext, a.stop,
    specToken x, scan, endOfFile, rfl, ?_⟩
  have eq : log.tokens = s.log.tokens ++ [x] := by simp [trace.Trace.tokens, seen]
  simp [eq, a.tokens]

private theorem lastRow {α : Type} (xs : List α) (x : α) : (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons => exact ih

private theorem rest_eq {kind : Spec.TypeScript.FileKind} {pos stop : Nat}
    {hp : pos ≤ src.length} (eq : pos = stop) (bound : stop ≤ src.length) :
    Full.firstPass src kind pos hp = Full.firstPass src kind stop bound := by
  subst stop
  rfl

theorem Acc.extend (a : Acc src k s c xs.val doneRows prior)
    (ext : full.Extends s t) {word : token.Token}
    (scan : Initial.scan src c.pos.val .normal k.spec.mode = .ok (specToken word))
    (more : (specToken word).kind ≠ .eof)
    {entry : {e : Full.FirstElement src k.spec // e.item.start = c.pos.val}}
    (read : Full.firstElement k.spec c.pos.val a.bound = .ok entry)
    {item : full.Parsed} {diag saved : Option error.ParseError}
    (node : full.NodeRel src t item entry.val.item.node entry.val.item.stop)
    (diagnostic : Saved diag entry.val.diagnostic)
    (written : Recorded s.log.entries t.log.entries entry.val.item.trace) (clean : t.log.Clean)
    (hs : Saved saved (prior.or (entry.val.diagnostic.map (Full.atToken (specToken word))))) :
    AdvancePost src k d c xs (.Ok (.More ⟨c.pos, item, ⟨s.log.live, t.log.live⟩, diag⟩
      ⟨item.span.stop, saved⟩)) t := by
  have seen := written.tokens
  have step := entry.val.item.progress
  rw [entry.property, node.1] at step
  let row : FirstElement := ⟨c.pos, item, ⟨s.log.live, t.log.live⟩, diag⟩
  have count : (xs.val ++ [row]).length ≤ item.span.stop.val := by
    rw [List.length_append, List.length_singleton]
    exact Nat.le_trans (Nat.succ_le_succ a.count) step.1
  refine ⟨step.1, doneRows ++ [entry.val], _, a.utf8, a.mode.trans (congrArg specMode ext.1.symm),
    ext.2.1, clean, (a.entries.grow ext).push ?_, ?_, hs, ?_, count, step.2, ?_⟩
  · refine ⟨entry.property, node, diagnostic, ?_, ?_, s.log.tokens.map specToken, [], ?_, ?_, ?_⟩
    · exact (trace.Trace.entries_length ext.2.1).symm.le
    · change trace.report ((t.log.entries.take t.log.live.val).drop s.log.live.val) = _
      rw [← trace.Trace.entries_length ext.2.1, List.take_length, ← trace.Trace.entries_length a.log]
      exact written.slice
    · simpa using seen
    · simp [trace.Trace.tokens_length a.log]
    · rw [← seen, List.length_map, trace.Trace.tokens_length ext.2.1]
  · simp [seen, a.tokens]
  · rw [lastRow]; exact node.1.symm
  · have eq := Full.firstAppend_step scan more read doneRows prior
    rw [rest_eq node.1 step.2] at eq
    exact a.original.trans eq

end seedbed_typescript.parser.full.file
