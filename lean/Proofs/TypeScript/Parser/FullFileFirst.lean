import Proofs.TypeScript.Parser.FullFileAdvance
import Proofs.TypeScript.Lexical.Validate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file

open Spec.TypeScript

def Gathered (src : Source) (k : FileKind) (depth : Nat) :
    core.result.Result (alloc.vec.Vec FirstElement × Usize × text.Span) dispatch.StageError →
    full.Parser → Prop
  | .Err e, _ => FirstResult src k depth (.Err e)
  | .Ok (items, stop, eof), s => FirstResult src k depth (.Ok ⟨k, s, items, stop, eof⟩)

private theorem loop_spec (src : Slice U8) (k : FileKind) (depth : Usize)
    (h32 : U32.max < Usize.max) (fuel : Nat)
    (s : full.Parser) (c : Cursor) (xs : alloc.vec.Vec FirstElement)
    (rows : Full.FirstRows (specSource src) k.spec) (prior : Option Initial.Failure)
    (a : Acc (specSource src) k s c xs.val rows prior)
    (bound : (specSource src).length - c.pos.val < fuel) :
    gather_loop c src k depth s xs ⦃ r t => Gathered (specSource src) k depth.val r t ⦄ := by
  induction fuel generalizing s c xs rows prior with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    unfold gather_loop
    step with advance_spec src s k depth c xs a h32 as ⟨r, t, out⟩
    cases r with
    | Err => erw [WP.spec_ok]; exact out
    | Ok value =>
      cases value with
      | End => erw [WP.spec_ok]; exact out
      | More x next =>
        obtain ⟨progress, rest, saved, ok⟩ := out
        have room := Nat.lt_of_le_of_lt a.count progress
        have remaining := Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le progress ok.bound) progress)
          (Nat.le_of_lt_succ bound)
        step with alloc.vec.Vec.push_spec xs x (by scalar_tac) as ⟨ys, eq⟩
        exact recur t next ys rest saved (by rw [eq]; exact ok) remaining

theorem gather_spec (src : Slice U8) (kind : FileKind) (depth : Usize) (s : full.Parser)
    (h32 : U32.max < Usize.max) (valid : validateUtf8 (specSource src) 0 = none)
    (mode : kind.spec.mode = specMode s.mode) (h : s.log.Valid) (empty : s.log.tokens = []) :
    gather src kind depth s ⦃ r t => Gathered (specSource src) kind depth.val r t ⦄ := by
  let c : Cursor := ⟨0#usize, none⟩
  have a : Acc (specSource src) kind s c [] [] none := by
    have clean := trace.Trace.clean_empty (s := s.log) (by simpa [trace.Trace.tokens] using empty)
    refine ⟨valid, mode, h, clean, .nil, by simp [empty], trivial, rfl, Nat.zero_le _, Nat.zero_le _, ?_⟩
    change Full.firstPass (specSource src) kind.spec 0 (Nat.zero_le _) =
      Full.firstAppend [] none (Full.firstPass (specSource src) kind.spec 0 (Nat.zero_le _))
    cases Full.firstPass (specSource src) kind.spec 0 (Nat.zero_le _) <;> rfl
  rw [gather]
  exact loop_spec src kind depth h32 _ s c (alloc.vec.Vec.new _) [] none a (Nat.lt_succ_self _)

theorem first_pass_spec (src : Slice U8) (kind : FileKind) (depth : Usize)
    (h32 : U32.max < Usize.max) :
    first_pass src kind depth ⦃ r => FirstResult (specSource src) kind depth.val r ⦄ := by
  rw [first_pass]
  apply WP.spec_bind (scanner.utf8.validate_utf8_spec src 0#usize)
  intro r valid
  cases r with
  | Err err =>
    rw [WP.spec_ok]
    refine Or.inr ⟨.Lexical err, .lexical (specLexError err), rfl, rfl, ?_⟩
    have invalid : validateUtf8 (specSource src) 0 = some (specLexError err) := valid.symm
    rw [invalid]
  | Ok =>
    apply WP.spec_bind (mode_spec kind)
    intro mode hm
    apply WP.spec_bind (full.Parser.empty_spec mode)
    rintro s ⟨hs, h, _, empty, _⟩
    apply WP.spec_bind (gather_spec src kind depth s h32 valid.symm (by rw [hs]; exact hm) h empty)
    rintro ⟨r, t⟩ gathered
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact gathered
    | Ok value =>
      obtain ⟨items, stop, eof⟩ := value
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      exact gathered

theorem FirstResult.not_miss {src : Source} {kind : FileKind} {depth : Nat}
    {r : core.result.Result FirstPass dispatch.StageError} (result : FirstResult src kind depth r) :
    r ≠ .Err (.Parse .Miss) := by
  intro eq
  subst r
  rcases result with limit | ⟨e, why, eq, syn, read⟩
  · cases limit
  cases eq
  change why = .miss at syn
  subst why
  cases hv : validateUtf8 src 0 with
  | none =>
    rw [hv] at read
    exact Full.firstPass_notMiss read
  | some =>
    rw [hv] at read
    cases read

theorem first_pass_ready (src : Slice U8) (kind : FileKind) (depth : Usize)
    (h32 : U32.max < Usize.max) :
    first_pass src kind depth ⦃ r => FirstResult (specSource src) kind depth.val r ∧
      ∀ target, r ≠ .Err (.Pending target) ⦄ := by
  apply WP.spec_mono (first_pass_spec src kind depth h32)
  intro r post
  refine ⟨post, ?_⟩
  intro target eq
  subst r
  rcases post with limit | ⟨_, _, eq, _⟩
  · exact limit.no_pending target rfl
  · cases eq

end seedbed_typescript.parser.full.file
