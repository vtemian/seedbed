import Proofs.PHP.Driver
import Spec.PHP.File
open Aeneas Aeneas.Std Result

namespace seedbed_php.initial.parser

def specFile : core.result.Result (alloc.vec.Vec Row) Error →
    Except Spec.PHP.Initial.Error (List Spec.PHP.Initial.Row)
  | .Ok rs => .ok (specRows rs)
  | .Err .Unsupported => .error .unsupported
  | .Err (.Unexpected e) => .error (specUnexpected e)

private theorem expand_ends (pos : Nat) (ts : List Token) :
    (expand pos ts).getLast? = some (Spec.PHP.Initial.eof (endPos pos ts)) := by
  induction ts generalizing pos with
  | nil => rfl
  | cons t ts ih =>
    cases ts
    · rfl
    · exact ih t.stop.val

private theorem end_pos {src : Slice U8} {ts : alloc.vec.Vec Token}
    (hs : Spec.PHP.Initial.scan (specSource src) 0 false = some (specTokens ts)) :
    endPos 0 ts.val = (specSource src).length := by
  have h := Spec.PHP.Initial.scan_ends hs
  rw [specTokens, expand_ends, Nat.zero_add] at h
  exact congrArg Spec.PHP.Initial.Token.stop (Option.some.inj h)

@[step]
theorem parse_spec (src : Slice U8) :
    parse src ⦃ r => specFile r = (Spec.PHP.Initial.parse (specSource src)).map Spec.PHP.Initial.encode ⦄ := by
  unfold parse Spec.PHP.Initial.parse
  step as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp [specFile, Except.map]
  | some ts =>
    have last := end_pos (src := src) (ts := ts) ho.symm
    step as ⟨r, hr⟩
    simp only [runTokens, alloc.vec.Vec.deref, Slice.from_val, last] at hr
    cases r <;> simp only [WP.spec_ok] <;> exact hr

theorem parse_derives (src : Slice U8) (tree : List Spec.PHP.Initial.Statement) :
    parse src ⦃ r => (∃ rs, r = .Ok rs ∧ Spec.PHP.Initial.decode (specRows rs) = some tree) ↔
      Spec.PHP.Initial.derives (specSource src) tree ⦄ := by
  apply WP.spec_mono (parse_spec src)
  intro r hr
  rw [← Spec.PHP.Initial.parse_encoded_iff, ← hr]
  cases r with
  | Ok => simp [specFile, Spec.PHP.Initial.decode_iff]
  | Err e => cases e <;> simp [specFile]

theorem parse_error_excludes (src : Slice U8) (tree : List Spec.PHP.Initial.Statement) :
    parse src ⦃ r => ∀ e, r = .Err e → ¬Spec.PHP.Initial.derives (specSource src) tree ⦄ := by
  apply WP.spec_mono (parse_derives src tree)
  intro r hr e he ht
  obtain ⟨rs, h, _⟩ := hr.mpr ht
  rw [he] at h
  contradiction

private def asciiBytes (s : String) : List U8 :=
  s.toList.map fun c => U8.ofNatCore (c.toNat % 256) (Nat.mod_lt _ (by decide))

private def mixed : Slice U8 :=
  Slice.from (asciiBytes "A<?php echo 1 + 2 * 3; ?>B") (by change 26 ≤ Usize.max; scalar_tac)

private def shortEcho : Slice U8 :=
  Slice.from (asciiBytes "A<?=1+2*3?>\r\nB") (by change 14 ≤ Usize.max; scalar_tac)

theorem parse_mixed :
    parse mixed ⦃ r => ∃ rs, r = .Ok rs ∧ Spec.PHP.Initial.decode (specRows rs) = some
      [.html 0 1, .echo 7 11 (.add (.term (.number 12)) 14 (.times (.number 16) 18 20)) 21 22,
        .empty 23 25, .html 25 26] ⦄ := by
  apply WP.spec_mono (parse_derives mixed _)
  intro r hr
  exact hr.mpr Spec.PHP.Initial.mixed_file

theorem parse_echo_tag :
    parse shortEcho ⦃ r => ∃ rs, r = .Ok rs ∧ Spec.PHP.Initial.decode (specRows rs) = some
      [.html 0 1, .echo 1 4 (.add (.term (.number 4)) 5 (.times (.number 6) 7 8)) 9 13,
        .html 13 14] ⦄ := by
  apply WP.spec_mono (parse_derives shortEcho _)
  intro r hr
  exact hr.mpr Spec.PHP.Initial.echo_tag

end seedbed_php.initial.parser
