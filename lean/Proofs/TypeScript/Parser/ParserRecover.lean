import Proofs.TypeScript.Parser.ParserReaderCommit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

def recovered (t : token.Token) : Option Packet → List Token
  | none => [specToken t]
  | some packet => packet.spec.tokens

private theorem replay_spec (src : Slice U8) (m : token.Mode) (t : token.Token)
    (other : (specToken t).goal ≠ .jsxChild) :
    replay src m t ⦃ packet =>
      recovered t packet = Initial.Doc.expandToken (specSource src) (specMode m) (specToken t) ⦄ := by
  unfold replay
  cases h : t.leading.val with
  | nil =>
    have plain : (specToken t).leading = [] := by simp [specToken, h]
    have empty : alloc.vec.Vec.is_empty t.leading = ok true := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, h]
    rw [empty, Std.bind_ok, Initial.Doc.expand_empty plain, WP.spec_ok]
    rfl
  | cons a rest =>
    have hv : 0 < t.leading.val.length := by simp [h]
    have origin : Initial.Doc.origin (specToken t) = a.span.start.val := by
      simp [specToken, h, Initial.Doc.origin, specTrivia, specSpan]
    have nonempty : alloc.vec.Vec.is_empty t.leading = ok false := by
      simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, h]
    simp only [nonempty, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    step as ⟨x, hx⟩
    have eq : x = a := by simpa [h] using hx
    subst x
    rw [Initial.Doc.expandToken, ite_eq_right other, origin]
    apply WP.spec_bind (scanner.scan_correct src a.span.start .Normal m)
    intro got hg
    rw [show specGoal .Normal = .normal by rfl] at hg
    rw [← hg]
    cases got with
    | Err => rw [WP.spec_ok]; rfl
    | Ok first =>
      simp only [specScan, show (specToken first).span.start = first.span.start.val by rfl,
        show (specToken t).span.start = t.span.start.val by rfl]
      split
      · rw [ite_eq_right (show ¬first.span.start.val < t.span.start.val by scalar_tac),
          WP.spec_ok]
        rfl
      rw [ite_eq_left (show first.span.start.val < t.span.start.val by scalar_tac)]
      apply WP.spec_bind (scanner.scan_correct src first.span.stop t.goal m)
      intro raw hr
      rw [show (specToken first).span.stop = first.span.stop.val by rfl,
        show (specToken t).goal = specGoal t.goal by rfl, ← hr]
      cases raw <;> rw [WP.spec_ok] <;> rfl

theorem recover_spec (src : Slice U8) (m : token.Mode) (t : token.Token) :
    recover src m t ⦃ packet =>
      recovered t packet = Initial.Doc.expandToken (specSource src) (specMode m) (specToken t) ⦄ := by
  unfold recover
  cases h : t.goal <;> first
    | exact replay_spec src m t (by simp [specToken, h, specGoal])
    | simp [Initial.Doc.expandToken, recovered, h, specToken, specGoal]

theorem append_item_spec (src : Slice U8) (m : token.Mode) (log : trace.Trace)
    (t : token.Token) (h : log.Valid) :
    append_item src m log t ⦃ r out =>
      Committed log (Initial.Doc.expandToken (specSource src) (specMode m) (specToken t)) r out ⦄ := by
  unfold append_item
  apply WP.spec_bind (recover_spec src m t)
  intro packet he
  rw [← he]
  cases packet with
  | none => exact push_spec log t h
  | some item => exact Packet.commit_spec item log h

end seedbed_typescript.parser.reader
