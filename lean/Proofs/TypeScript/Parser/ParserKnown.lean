import Proofs.TypeScript.Parser.ParserInput
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Lexical.Scan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

def Ahead.Of (a : Ahead) (src : Slice U8) : Prop :=
  scanner.scan src a.pos .Normal a.mode = ok a.token

class Input.Fresh (src : Input) : Prop where
  known : ∀ a, src.ahead = some a → a.Of src.src

instance Input.fresh_plain (bytes : Slice U8) (entry : Option Usize)
    (js : Option full.javascript.SourceType) :
    Input.Fresh ⟨bytes, entry, none, js⟩ := ⟨by simp⟩

abbrev Input.seeing (src : Input) (a : Ahead) : Input := { src with ahead := some a }

theorem Input.seeing_fresh (src : Input) {a : Ahead} (h : a.Of src.src) :
    (src.seeing a).Fresh := ⟨by rintro _ ⟨⟩; exact h⟩

theorem Ahead.Of.same {a b : Ahead} {src : Slice U8} (ha : a.Of src) (hb : b.Of src)
    (pos : a.pos = b.pos) (mode : a.mode = b.mode) : a = b := by
  obtain ⟨p, m, x⟩ := a
  obtain ⟨_, _, y⟩ := b
  dsimp only at pos mode
  subst pos mode
  have eq : (ok x : Result _) = ok y := ha.symm.trans hb
  have eq : x = y := by simpa using eq
  rw [eq]

theorem Ahead.read_spec (src : Slice U8) (pos : Usize) (mode : token.Mode) :
    Ahead.read src pos mode ⦃ a => a.Of src ∧ a.pos = pos ∧ a.mode = mode ⦄ := by
  obtain ⟨r, eq, _⟩ := file.result_of_spec (scanner.scan_correct src pos .Normal mode)
  rw [Ahead.read, eq, Std.bind_ok, WP.spec_ok]
  exact ⟨eq, rfl, rfl⟩

private theorem join_loop_spec (a : alloc.vec.Vec token.Trivia) (b : Slice token.Trivia) (i : Usize)
    (room : a.val.length + (b.val.length - i.val) ≤ Usize.max) :
    join_loop a b i ⦃ out => out.val = a.val ++ b.val.drop i.val ⦄ := by
  unfold join_loop
  dsimp only
  split
  · have hi : i.val < b.val.length := by scalar_tac
    have space := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hi)) room
    step as ⟨x, hx⟩
    step with alloc.vec.Vec.push_spec a x space as ⟨values, eq⟩
    step as ⟨j, hj⟩
    have room' : values.val.length + (b.val.length - j.val) ≤ Usize.max := by
      rw [eq, List.length_append, List.length_singleton]
      scalar_tac
    apply WP.spec_mono (join_loop_spec values b j room')
    intro out ids
    rw [ids, List.drop_eq_getElem_cons hi, ← hx]
    simp [eq, hj]
  · rw [List.drop_eq_nil_of_le (by scalar_tac)]
    simp
termination_by b.val.length - i.val
decreasing_by scalar_decr_tac

theorem join_spec (a : alloc.vec.Vec token.Trivia) (b : Slice token.Trivia)
    (room : a.val.length + b.val.length ≤ Usize.max) :
    join a b ⦃ out => out.val = a.val ++ b.val ⦄ := by
  unfold join
  exact join_loop_spec a b 0#usize (by simpa using room)

private theorem copied_spec (t : token.Token) :
    copied t ⦃ out => specToken out = specToken t ⦄ := by
  unfold copied alloc.vec.Vec.with_capacity
  have deref : (alloc.vec.Vec.deref t.leading).val = t.leading.val := by simp [alloc.vec.Vec.deref]
  step with join_spec (alloc.vec.Vec.new token.Trivia) (alloc.vec.Vec.deref t.leading)
    (by simp [deref]) as ⟨leading, eq⟩
  rw [deref] at eq
  simp [specToken, eq]

private theorem same_mode_spec (a b : token.Mode) :
    same_mode a b ⦃ r => r = true → a = b ⦄ := by
  cases a <;> cases b <;> simp [same_mode]

@[step]
theorem known_scan_spec (src : Input) [fresh : src.Fresh] (pos : Usize) (goal : token.Goal)
    (mode : token.Mode) :
    known_scan src pos goal mode ⦃ out =>
      specScan out = Initial.scan (specSource src.src) pos.val (specGoal goal) (specMode mode) ⦄ := by
  have plain := scanner.scan_correct src.src pos goal mode
  unfold known_scan
  cases saved : src.ahead with
  | none => exact plain
  | some a =>
    dsimp only
    split
    next at_pos =>
      cases goal <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      case Normal =>
        apply WP.spec_bind (same_mode_spec a.mode mode)
        intro b same
        cases b with
        | false => exact plain
        | true =>
          have eq := fresh.known a saved
          rw [Ahead.Of, at_pos, same rfl] at eq
          simp only [↓reduceIte]
          cases found : a.token with
          | Err => exact plain
          | Ok t =>
            rw [eq, found, WP.spec_ok] at plain
            apply WP.spec_bind (copied_spec t)
            intro out copy
            rw [WP.spec_ok, ← plain]
            exact congrArg ScanResult.ok copy
      all_goals exact plain
    next => exact plain

end seedbed_typescript.parser.reader
