import Proofs.TypeScript.Parser.FullFileSelect
import Proofs.TypeScript.Parser.FullFileFirst
import Spec.TypeScript.Full.FileSelectReady
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_reparse

open Spec.TypeScript

structure Selected.Valid (src : Source) (kind : file.FileKind) (out : Selected)
    (f : Full.SourceFile src kind.spec) : Prop where
  fileKind : out.kind = kind
  mode : kind.spec.mode = specMode out.state.mode
  log : out.state.log.Valid
  original : (priorLog out).Valid
  decisionEq : out.prior.map Prod.snd = decision f.first
  entries : file.Entries src {out.state with log := priorLog out} out.first.val f.first
  priorTokens : ∃ t, Initial.scan src ((f.first.getLast?.map (·.item.stop)).getD 0)
      .normal kind.spec.mode = .ok t ∧ t.kind = .eof ∧
    (priorLog out).tokens.map specToken = (f.first.flatMap fun e => e.item.trace.tokens) ++ [t]
  statements : full.ItemsRel src out.state out.statements
    ⟨⟨0, f.selected.stop⟩, f.statements, false⟩ f.selected.stop
  eof : f.selected.eof.span = specSpan out.eof
  trace : out.state.log.tokens.map specToken = f.trace.tokens

theorem Selected.Valid.choice {src : Source} {kind : file.FileKind}
    {out : Selected} {f : Full.SourceFile src kind.spec} (h : out.Valid src kind f) :
    out.prior.isSome = Full.needsReparse f.first := by
  have eq := congrArg Option.isSome h.decisionEq
  cases again : Full.needsReparse f.first <;> simpa [decision, again] using eq

theorem Selected.Valid.first_replaced_spec {src : Source} {kind : file.FileKind}
    {out : Selected} {f : Full.SourceFile src kind.spec} (h : out.Valid src kind f) :
    out.first_replaced = ok (if Full.needsReparse f.first then
      f.first.head?.map fun e => e.mark.candidate else none) := by
  rw [first_replaced_eq, h.decisionEq, decision]
  cases Full.needsReparse f.first <;> rfl

theorem Selected.Valid.reparsed_spec {src : Source} {kind : file.FileKind}
    {out : Selected} {f : Full.SourceFile src kind.spec} (h : out.Valid src kind f) :
    out.reparsed = ok (Full.needsReparse f.first) := by
  rw [reparsed_eq, h.choice]

theorem Selected.Valid.resolved {src : Source} {kind : file.FileKind}
    {out : Selected} {f : Full.SourceFile src kind.spec} (h : out.Valid src kind f) :
    full.Resolved src out.state out.statements.values.val f.statements := by
  have eq := h.statements.2
  rw [full.resolveItems, ite_eq_left h.statements.bounds] at eq
  obtain ⟨values, read, same⟩ := Option.map_eq_some_iff.mp eq
  have roots : values = f.statements := congrArg (fun x : Initial.Items Full.Node => x.values) same
  rw [← roots]
  exact read

theorem Selected.Valid.indicator_spec {src : Slice U8} {kind : file.FileKind}
    {out : Selected} {f : Full.SourceFile (specSource src) kind.spec}
    (h : out.Valid (specSource src) kind f) :
    file_module.indicator src out.state out.statements ⦃ r =>
      full.resolveOptional (full.decode (specSource src) out.state.nodes.val) r = some f.indicator ⦄ :=
  file_module.source_indicator_spec src out.state out.statements f h.resolved

def ReadPost (src : Source) (kind : file.FileKind) (depth : Nat) : Output → Prop
  | .Err err => Problem src depth (Full.readSourceFile src kind.spec) err
  | .Ok out => ∃ f, Full.readSourceFile src kind.spec = .ok f ∧ out.Valid src kind f

private theorem mode_eq {a b : token.Mode} (h : specMode a = specMode b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem after_first {src : Source} {first : file.FirstPass}
    {xs : Full.FirstRows src first.kind.spec} (h : first.Valid src xs) :
    Full.readSourceFile src first.kind.spec =
      match chosen : Full.selectPass (Full.needsReparse xs) 0 (Nat.zero_le _) (Full.firstCursor xs) with
      | .error why => .error why
      | .ok picked => .ok ⟨xs, h.read, picked, chosen⟩ := by
  simp only [Full.readSourceFile, h.utf8]
  split
  · rename_i read
    rw [h.read] at read
    contradiction
  rename_i read
  rw [h.read] at read
  cases read
  split <;> rename_i l <;> split <;> rename_i r <;> rw [l] at r <;> cases r <;> rfl

private theorem from_answer {src : Source} {first : file.FirstPass} {d : Nat} {r : Output}
    {xs : Full.FirstRows src first.kind.spec} (h : first.Valid src xs)
    (a : Answer src first.kind first.state first.entries.val d (decision xs) []
      (Full.selectionRows (Full.needsReparse xs) 0 (Nat.zero_le _) (Full.firstCursor xs)) r) :
    ReadPost src first.kind d r := by
  cases r with
  | Err err =>
    rcases a with limit | ⟨e, why, eq, syn, failed⟩
    · exact .inl limit
    refine .inr ⟨e, why, eq, syn, ?_⟩
    rw [Full.selectionRows] at failed
    rw [after_first h]
    split <;> rename_i hs <;> rw [hs] at failed
    · cases failed
      rfl
    · contradiction
  | Ok out =>
    obtain ⟨rows, stop, eof, hit, valid⟩ := a
    unfold Full.selectionRows at hit
    cases chosen : Full.selectPass (Full.needsReparse xs) 0 (Nat.zero_le _)
        (Full.firstCursor xs) with
    | error => rw [chosen] at hit; contradiction
    | ok picked =>
      rw [chosen] at hit
      cases hit
      let f : Full.SourceFile src first.kind.spec := ⟨xs, h.read, picked, chosen⟩
      have ext : full.Extends first.state {out.state with log := priorLog out} :=
        ⟨mode_eq (valid.mode.symm.trans h.mode),
          by rw [valid.original]; exact h.log, valid.oldNodes, by simp [valid.original]⟩
      refine ⟨f, ?_, valid.fileKind, valid.mode, valid.log, ?_, valid.choice, ?_, ?_,
        valid.statements, valid.eofSpan, valid.trace⟩
      · rw [after_first h]
        split
        · rename_i hs
          rw [chosen] at hs
          contradiction
        rename_i hs
        rw [chosen] at hs
        cases hs
        rfl
      · rw [valid.original]
        exact h.log
      · rw [valid.entriesEq]
        exact h.entries.grow ext
      · obtain ⟨word, hs, endFile, _, seen⟩ := h.endToken
        rw [h.stop] at hs
        exact ⟨word, hs, endFile, by rw [valid.original]; exact seen⟩

theorem read_selected_spec (src : Slice U8) (kind : file.FileKind) (depth : Usize)
    (h32 : U32.max < Usize.max) :
    read_selected src kind depth ⦃ r => ReadPost (specSource src) kind depth.val r ⦄ := by
  rw [read_selected]
  apply WP.spec_bind (file.first_pass_spec src kind depth h32)
  intro r post
  cases r with
  | Err err =>
    rw [WP.spec_ok]
    rcases post with limit | ⟨e, why, eq, syn, failed⟩
    · exact .inl limit
    refine .inr ⟨e, why, eq, syn, ?_⟩
    unfold Full.readSourceFile
    cases h : validateUtf8 (specSource src) 0 with
    | some issue =>
      rw [h] at failed
      rw [failed]
    | none =>
      simp only [h] at failed
      dsimp only
      split
      · rename_i read
        rw [failed] at read
        cases read
        rfl
      rename_i read
      rw [failed] at read
      contradiction
  | Ok first =>
    obtain ⟨rfl, xs, valid⟩ := post
    apply WP.spec_mono (select_spec src first depth h32 valid)
    intro result answer
    exact from_answer valid answer

theorem ReadPost.not_miss {src : Source} {kind : file.FileKind} {depth : Nat}
    {r : Output} (post : ReadPost src kind depth r) :
    r ≠ .Err (.Parse .Miss) := by
  intro eq
  subst r
  rcases post with limit | ⟨e, why, eq, syn, failed⟩
  · cases limit
  cases eq
  change why = .miss at syn
  subst why
  exact Full.readSourceFile_notMiss failed

theorem ReadPost.enough {src : Source} {kind : file.FileKind} {depth : Nat}
    {error : dispatch.StageError} (post : ReadPost src kind depth (.Err error))
    (budget : Full.ranks.fuel src ≤ depth) :
    error = .Parse .TooLarge ∨ ∃ e why, error = .Parse e ∧ file.Syntax e why ∧
      Full.readSourceFile src kind.spec = .error why := by
  rcases post with limit | ordinary
  · exact .inl (limit.enough budget)
  · exact .inr ordinary

theorem read_selected_ready (src : Slice U8) (kind : file.FileKind) (depth : Usize)
    (h32 : U32.max < Usize.max) :
    read_selected src kind depth ⦃ r => ReadPost (specSource src) kind depth.val r ∧
      ∀ target, r ≠ .Err (.Pending target) ⦄ := by
  apply WP.spec_mono (read_selected_spec src kind depth h32)
  intro r post
  refine ⟨post, ?_⟩
  intro target eq
  subst r
  rcases post with limit | ⟨_, _, eq, _⟩
  · exact limit.no_pending target rfl
  · cases eq

end seedbed_typescript.parser.full.file_reparse
