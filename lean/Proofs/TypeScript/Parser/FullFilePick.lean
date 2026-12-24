import Proofs.TypeScript.Parser.FullFileCursor
import Proofs.TypeScript.Parser.FullFileTrace
import Proofs.TypeScript.Parser.FullFileElement
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_reparse

open Spec.TypeScript

abbrev Problem {α : Type} (src : Source) (d : Nat)
    (answer : Except Initial.Failure α) (why : dispatch.StageError) : Prop :=
  file.Limit src d why ∨ ∃ e reason, why = .Parse e ∧ file.Syntax e reason ∧ answer = .error reason

structure Ready (src : Slice U8) (original : full.Parser) (plan : Plan) (s : full.Parser)
    (p : Point) (c : Full.FileCursor (specSource src) plan.kind.spec) : Prop where
  width : U32.max < Usize.max
  regular : plan.kind.spec.ambient = false
  prior : plan.original = original.log
  valid : original.log.Valid
  mode : plan.kind.spec.mode = specMode s.mode
  log : s.log.Valid
  nodes : original.nodes.val <+: s.nodes.val
  row : file_cursor.Valid (specSource src) original plan.entries.val plan.candidates.val p.cursor c
  bound : p.pos.val ≤ (specSource src).length
  aligned : Full.Aligned p.pos.val c

variable {src : Slice U8} {original s u : full.Parser} {plan : Plan} {p : Point}
  {c : Full.FileCursor (specSource src) plan.kind.spec} {t : token.Token}

def Ready.rows (h : Ready src original plan s p c) :=
  Full.selectionRows true p.pos.val h.bound c

structure Taken (h : Ready src original plan s p c) (item : full.Parsed) (out : full.Parser)
    (e : Full.FileElement (specSource src) plan.kind.spec) : Prop where
  pick : Full.Pick true c e
  start : e.start = p.pos.val
  node : full.NodeRel (specSource src) out item e.node e.stop
  trace : out.log.tokens.map specToken = s.log.tokens.map specToken ++ e.trace.tokens
  mode : out.mode = s.mode
  valid : out.log.Valid
  nodes : s.nodes.val <+: out.nodes.val
  select : h.rows = Full.addSelection e
    (Full.selectionRows true e.stop e.progress.2 (Full.nextCursor true c e.stop))

def PickPost (h : Ready src original plan s p c)
    (r : core.result.Result full.Parsed dispatch.StageError) (out : full.Parser) : Prop :=
  match r with
  | .Err err => Problem (specSource src) plan.depth.val h.rows err
  | .Ok item => ∃ e, Taken h item out e

theorem pick_spec (h : Ready src original plan s p c)
    (scanned : Initial.scan (specSource src) p.pos.val .normal plan.kind.spec.mode =
      .ok (specToken t)) (ne : (specToken t).kind ≠ .eof) :
    pick src plan s p t.span.start ⦃ r out => PickPost h r out ⦄ := by
  have aligned := h.aligned
  have row := h.row
  rcases p with ⟨pos, cursor⟩
  change file_cursor.Valid _ _ _ _ cursor c at row
  rw [pick]
  cases row with
  | done =>
    change Full.FirstPath _ _ _ [] at aligned
    cases aligned with
    | finish hs eof =>
      rw [scanned] at hs
      cases hs
      exact False.elim (ne eof)
  | @retain i x xs entries =>
    change Full.FirstPath _ _ _ (x :: xs) at aligned
    cases aligned with
    | cons _ _ start _ =>
      have hi := entries.index
      dsimp only
      rw [keep]
      step as ⟨entry, he⟩
      subst entry
      have valid := entries.head
      have same := valid.diagnostic
      have eq := Full.selection_retain (again := true) (xs := xs) (hp := h.bound) scanned ne start
      cases hd : plan.entries.val[i.val].diagnostic <;> cases hx : x.diagnostic <;>
        simp only [hd, hx, file.Saved] at same
      case some.some reason why =>
        obtain ⟨r, hr, found⟩ := file.at_token_eq (t := t) same
        simp only [hr, Std.bind_ok]
        erw [WP.spec_ok]
        exact .inr ⟨r, _, rfl, found, by rw [Ready.rows, eq, hx]⟩
      case none.none =>
        rw [h.prior]
        apply WP.spec_bind (file_trace.append_spec original.log s.log _ h.valid h.log valid.tokens)
        rintro ⟨r, log⟩ ⟨ok, (⟨rfl, size⟩ | ⟨rfl, copied⟩)⟩
        · erw [WP.spec_ok]
          exact .inl (.capacity {s with log} ok (.inr size))
        erw [WP.spec_ok]
        refine ⟨x.item, .keep hx, start, ?_, copied, rfl, ok, by simp, by rw [Ready.rows, eq, hx]⟩
        exact ⟨valid.node.1, valid.node.2.1, valid.node.2.2.grow h.nodes⟩
  | @reparse i xs entries =>
    simp only [file.request_eq, Std.bind_ok]
    let q : full.Request := ⟨pos, plan.depth, full.project (Full.FilePass.reparse.context plan.kind.spec)⟩
    apply WP.spec_bind (file.element_spec src s q plan.kind.spec .reparse h.mode rfl h.log h.width h.bound)
    rintro ⟨r, out⟩ ⟨ext, result⟩
    cases r with
    | Ok item =>
      obtain ⟨e, start, pass, node, trace⟩ := result
      erw [WP.spec_ok]
      exact ⟨e, .replace rfl h.regular pass, start, node, seedbed_typescript.trace.Trace.tokens_of_seen trace,
        ext.1, ext.2.1, ext.2.2.1,
        Full.selection_retry_hit h.regular scanned ne e start pass⟩
    | Err err =>
      rcases result.2 with limit | ⟨reason, why, rfl, syn, failed⟩
      · have retained : ∀ (code : error.ParseError),
            file.Limit (specSource src) plan.depth.val (.Parse code) →
            file.at_token code t.span.start = ok code := by
          intro code limited
          rcases limited.resources with eq | eq <;> cases eq <;> rfl
        cases err with
        | Pending target => exact False.elim (limit.no_pending target rfl)
        | Parse code =>
          change (do
            let actual ← file.at_token code t.span.start
            ok (core.result.Result.Err (dispatch.StageError.Parse actual), out))
            ⦃ r out => PickPost h r out ⦄
          rw [retained code limit, Std.bind_ok, WP.spec_ok]
          exact .inl limit
      obtain ⟨r, hr, found⟩ := file.at_token_eq (t := t) syn
      change (do
        let actual ← file.at_token reason t.span.start
        ok (core.result.Result.Err (dispatch.StageError.Parse actual), out))
        ⦃ r out => PickPost h r out ⦄
      rw [hr, Std.bind_ok, WP.spec_ok]
      exact .inr ⟨r, _, rfl, found, Full.selection_retry_fail h.regular scanned ne failed⟩

end seedbed_typescript.parser.full.file_reparse
