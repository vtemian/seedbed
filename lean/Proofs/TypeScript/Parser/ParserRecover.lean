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
    rw [empty, Std.bind_ok, ite_eq_left rfl, Initial.Doc.expand_empty plain, WP.spec_ok]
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
    rw [eq]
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
      by_cases order : first.span.start.val < t.span.start.val
      case neg =>
        have ge : first.span.start ≥ t.span.start := Nat.le_of_not_lt order
        rw [ite_eq_left ge, ite_eq_right order, WP.spec_ok]
        rfl
      have lt : ¬first.span.start ≥ t.span.start := Nat.not_le.mpr order
      rw [ite_eq_right lt, ite_eq_left order]
      apply WP.spec_bind (scanner.scan_correct src first.span.stop t.goal m)
      intro raw hr
      rw [show (specToken first).span.stop = first.span.stop.val by rfl,
        show (specToken t).goal = specGoal t.goal by rfl, ← hr]
      cases raw <;> rw [WP.spec_ok] <;> rfl

theorem recover_spec (src : Slice U8) (m : token.Mode) (t : token.Token) :
    recover src m t ⦃ packet =>
      recovered t packet = Initial.Doc.expandToken (specSource src) (specMode m) (specToken t) ⦄ := by
  have eq : recover src m t = (if (specToken t).goal = .jsxChild then ok none else replay src m t) := by
    rcases t with ⟨_, _, _, g, _⟩
    cases g <;> simp [recover, specToken, specGoal]
  rw [eq]
  split
  next child => rw [WP.spec_ok, Initial.Doc.expandToken, ite_eq_left child]; rfl
  next other => exact replay_spec src m t other

theorem append_item_spec (src : Slice U8) (m : token.Mode) (log : trace.Trace)
    (x : trace.Slot) (h : log.Valid) (openSlot : x.boundary = false)
    (stable : Initial.Doc.Stable (specSource src) (specMode m) (specToken x.token)) :
    append_item src m log x ⦃ r out =>
      Committed log (trace.physical (specSource src) (specMode m) [x]) r out ⦄ := by
  unfold append_item
  apply WP.spec_bind (recover_spec src m x.token)
  intro packet he
  cases packet with
  | none =>
    rw [trace.physical_raw he.symm]
    exact push_slot log x h openSlot
  | some item => exact Packet.commit_spec item log x h openSlot stable he

end seedbed_typescript.parser.reader
