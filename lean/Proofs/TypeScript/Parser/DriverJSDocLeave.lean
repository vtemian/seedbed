import Proofs.TypeScript.Parser.ParserFinish
import Proofs.TypeScript.Parser.DriverLoop
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_type

open Spec.TypeScript

theorem leave_spec {src : reader.Input} [src.Fresh] {s t : full.Parser} {m : Mode} {pos d : Nat}
    {a : Initial.Reply Full.Node} {r : Reply} (h : s.log.Valid) (hm : m = specMode t.mode)
    (stable : Full.Read.StableReply src.spec.bytes m a)
    (post : dispatch.StagePost (dispatch.CursorValue src.spec.bytes pos) s r t a) :
    leave src t s.log.live r ⦃ next u =>
      Delivers src d (fun v out => dispatch.StagePost (dispatch.CursorValue src.spec.bytes pos)
        s v out (src.spec.leave m a)) next u ⦄ := by
  unfold leave
  cases r with
  | Err err =>
    rw [WP.spec_ok]
    exact Delivers.done (reader.finish_error (src := src) (m := m) post)
  | Ok x =>
    apply WP.spec_bind (reader.finish_spec (src := src) h hm stable post)
    rintro ⟨r, log⟩ done
    cases r with
    | Err => simp [failed]; exact Delivers.done done
    | Ok item => cases item; erw [WP.spec_ok]; exact Delivers.done done

end seedbed_typescript.parser.driver.jsdoc_type
