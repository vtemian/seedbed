import Proofs.TypeScript.Parser.ParserExpandTrace
import Proofs.TypeScript.Parser.ParserInput
import Proofs.TypeScript.Parser.Dispatch
import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.JSDocHintReply
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

def finishReply (x : dispatch.Value) :
    core.result.Result Unit error.ParseError → core.result.Result dispatch.Value dispatch.StageError
  | .Ok _ => .Ok x
  | .Err e => .Err (.Parse e)

variable {src : Input} {s t : full.Parser} {pos : Nat} {m : Mode} {a : Initial.Reply Full.Node}
  {x : dispatch.Value}

theorem finish_spec [src.Fresh] (h : s.log.Valid) (hm : m = specMode t.mode)
    (stable : Full.Read.StableReply src.spec.bytes m a)
    (post : dispatch.StagePost (dispatch.CursorValue src.spec.bytes pos) s (.Ok x) t a) :
    finish src t.mode t.log s.log.live ⦃ r log =>
      dispatch.StagePost (dispatch.CursorValue src.spec.bytes pos) s (finishReply x r)
        { t with log } (src.spec.leave m a) ⦄ := by
  rcases src with ⟨bytes, _ | entry, _, _⟩
  case some =>
    rw [finish, WP.spec_ok]
    exact post
  subst m
  obtain ⟨ext, value, stop, tr, rfl, relation, seen⟩ := post
  unfold finish
  apply WP.spec_mono (expand_spec bytes t.mode s.log t.log h ext.2.1 ext.2.2.2
    seen (stable value stop tr rfl))
  rintro ⟨r, log⟩ ⟨valid, more, done⟩
  have grow : full.Extends s { t with log } := ⟨ext.1, valid, ext.2.2.1, more⟩
  rcases done with ⟨rfl, size⟩ | ⟨rfl, physical⟩
  · exact ⟨grow, Or.inr (size ▸ (show log.live.val ≤ log.slots.val.length from valid))⟩
  · exact ⟨grow, value, stop, Initial.Doc.expandTrace (specSource bytes) (specMode t.mode) tr,
      rfl, relation, physical⟩

theorem finish_error {e : dispatch.StageError}
    (post : dispatch.StagePost (dispatch.CursorValue src.spec.bytes pos) s (.Err e) t a) :
    dispatch.StagePost (dispatch.CursorValue src.spec.bytes pos) s (.Err e) t
      (src.spec.leave m a) := by
  rcases src with ⟨bytes, _ | entry, _, _⟩
  case some => exact post
  obtain ⟨ext, fail⟩ := post
  refine ⟨ext, ?_⟩
  cases e with
  | Pending target =>
    rw [fail.2]
    exact ⟨fail.1, rfl⟩
  | Parse error =>
    cases error
    case Miss =>
      rw [fail.2]
      exact ⟨fail.1, rfl⟩
    case TooLarge => exact fail
    all_goals rw [fail]; rfl

theorem finish_rollback [src.Fresh] (h : s.log.Valid) (hm : m = specMode t.mode)
    (stable : Full.Read.StableReply src.spec.bytes m a)
    (post : dispatch.StagePost (dispatch.CursorValue src.spec.bytes pos) s (.Ok x) t a) :
    (do let (_, log) ← finish src t.mode t.log s.log.live
        trace.Trace.rewind log s.log.live) ⦃ out =>
      out.Valid ∧ out.live = s.log.live ∧ out.tokens = s.log.tokens ⦄ := by
  apply WP.spec_bind (finish_spec (src := src) h hm stable post)
  rintro ⟨r, log⟩ ⟨ext, _⟩
  apply WP.spec_mono (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, same, entries⟩
  exact ⟨valid, same, congrArg (List.map trace.Slot.token) entries⟩

end seedbed_typescript.parser.reader
