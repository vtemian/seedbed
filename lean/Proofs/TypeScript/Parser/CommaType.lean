import Proofs.TypeScript.Parser.TypeStep
import Proofs.TypeScript.Parser.Sequence
import Proofs.TypeScript.Parser.Take
import Proofs.TypeScript.Parser.TypeArgument
import Proofs.TypeScript.Parser.TypeArgumentsEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

theorem comma_type_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (ih : TypeSpec src depth) :
    comma_type src s pos depth ⦃ r out =>
      Post false (fun p => p.span.stop.val) (fun t p v => Means (specSource src) t.arena p.id v.2 ∧
        pos.val < p.span.stop.val ∧ p.span.stop.val ≤ (specSource src).length) s r out
        (commaTypeReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  let call := run grammar (specSource src) depth.val
  unfold comma_type commaTypeReply
  simp only [eval_seq, tok]
  apply Post.bind (Parser.parser_take_spec s src pos .Normal .Comma h .type_arguments call)
  · intro e t
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro comma t x _ ht hv _ _ ⟨_, lo, hi⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← ht]
  apply WP.spec_mono (type_argument_spec src t comma.stop depth hv ih)
  rintro ⟨r, out⟩ ⟨hm, vo, ha, hl, hr⟩
  refine ⟨hm, vo, ha, hl, ?_⟩
  cases r with
  | Err e =>
    cases e with
    | Miss => exact ⟨fun _ => hr.1 rfl, by rw [hr.2]; rfl⟩
    | TooLarge => exact hr
    | Lexical _ | SyntaxError _ | Exhausted => rw [hr]; rfl
  | Ok p =>
    obtain ⟨v, tr, he, ⟨_, hn⟩, ht⟩ := hr
    have hb := (eval_safe (run_safe grammar (specSource src) depth.val) Initial.typeArgument
      (.root (specMode t.mode)) comma.stop.val hi v _ tr he).bounds
    exact ⟨(x, v), tr, by simp [bindReply, he, Derivation.append],
      ⟨hn, Nat.lt_of_lt_of_le lo hb.1, hb.2⟩, ht⟩

end seedbed_typescript.parser.types
