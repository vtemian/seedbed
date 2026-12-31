import Proofs.CheckedFile
import Proofs.Lexical.LineLoop
import Proofs.PackedSignificant
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

theorem parse_checked_significant_eq (source : Slice U8) (tokens : Slice token.Token)
    (sig : alloc.vec.Vec token.Token) (hs : sig.val = tokens.val.filter parser.Significant)
    (h32 : U32.max < Usize.max) (hlen : tokens.length + 2 ≤ Usize.max) :
    check.parse_checked_significant source sig = check.parse_checked source tokens := by
  obtain ⟨r, hr, h⟩ := stream_inputs (parser.parse_significant_correct source tokens sig hs h32 hlen)
  unfold check.parse_checked_significant check.parse_checked
  cases r with
  | Ok pair =>
    obtain ⟨arena, scan, kept⟩ := pair
    have hk : kept.val = sig.val := h.2.2
    have same : tokens.val.filter parser.Significant = kept.deref.val := by
      simpa [alloc.vec.Vec.deref, hk] using hs.symm
    have tracked : parser.parse_tracked source tokens = ok (.Ok (arena, scan)) := by
      rw [parser.parse_tracked, parser.significant_tokens_exact tokens sig hs, bind_ok, hr,
        bind_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rfl
    simp only [tracked, hr, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    let finish (c : Result (core.result.Result Unit error.ParseError)) :
        Result (core.result.Result tree.Tree error.ParseError) := do
      let r ← c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => ok (.Ok arena)
      | .Break e =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          tree.Tree (core.convert.FromSame error.ParseError) e
    exact congrArg finish (check_parsed_filtered source tokens kept.deref same arena scan).symm
  | Err _ =>
    simp [parser.parse_tracked, parser.significant_tokens_exact tokens sig hs, hr,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem parse_checked_packed_eq (source : Slice U8) (tokens : Slice token.Token)
    (p : packed.PackedTokens) (hp : p.val = tokens.val) (h32 : U32.max < Usize.max)
    (hlen : tokens.length + 2 ≤ Usize.max) :
    check.parse_checked_packed source p = check.parse_checked source tokens := by
  obtain ⟨sig, hv, hs⟩ := stream_inputs (packed.into_significant_spec p (by rw [hp]; scalar_tac))
  rw [hp] at hs
  rw [check.parse_checked_packed, hv, bind_ok]
  exact parse_checked_significant_eq source tokens sig hs h32 hlen

theorem parse_checked_packed_correct (source : Slice U8) (tokens : Slice token.Token)
    (p : packed.PackedTokens) (hp : p.val = tokens.val) (h32 : U32.max < Usize.max)
    (hlen : tokens.length + 2 ≤ Usize.max) :
    check.parse_checked_packed source p ⦃ r => CheckedAgrees source tokens r ⦄ := by
  rw [parse_checked_packed_eq source tokens p hp h32 hlen]
  exact parse_checked_correct source tokens h32 hlen

theorem parse_checked_from_tokens_eq (source : Slice U8) (tokens : Slice token.Token)
    (h32 : U32.max < Usize.max) (hlen : tokens.length + 2 ≤ Usize.max) :
    (do
      let p ← packed.PackedTokens.from_tokens tokens
      check.parse_checked_packed source p) = check.parse_checked source tokens := by
  obtain ⟨p, hp, hv, _⟩ := stream_inputs (packed.from_tokens_spec tokens)
  rw [hp, bind_ok, parse_checked_packed_eq source tokens p hv h32 hlen]

def checkedResult {α : Type} (tokens : Result (core.result.Result α error.LexError))
    (parse : α → Result (core.result.Result tree.Tree error.ParseError)) :
    Result (Except error.LexError (core.result.Result tree.Tree error.ParseError)) := do
  let r ← tokens
  match r with
  | .Ok ts =>
    let t ← parse ts
    ok (.ok t)
  | .Err e => ok (.error e)

theorem tokenize_then_parse_checked_packed_eq (source : Slice U8) (h32 : U32.max < Usize.max)
    (hsize : 2 * source.length + 4 ≤ Usize.max) :
    checkedResult (lexer.tokenize_packed source) (check.parse_checked_packed source) =
      checkedResult (lexer.tokenize source) (fun ts => check.parse_checked source ts.deref) := by
  have hl : 2 * source.length + 2 ≤ Usize.max := by scalar_tac
  obtain ⟨r, hr, h⟩ := stream_inputs (lexer.tokenize_packed_count source hl)
  rw [← Proofs.Lexical.Lines.tokenize_packed_eq source hl, hr]
  cases r with
  | Ok p =>
    have hc : p.val.length ≤ 2 * source.length + 2 := h.2
    obtain ⟨v, hv, he⟩ := stream_inputs (packed.into_tokens_spec p (Nat.le_trans hc hl))
    have same : p.val = v.deref.val := by simpa [alloc.vec.Vec.deref] using he.symm
    have size : v.deref.length + 2 ≤ Usize.max := by
      simp only [Slice.length, ← same]
      scalar_tac
    simp only [checkedResult, expandTokens, hv, bind_ok,
      parse_checked_packed_eq source v.deref p same h32 size]
  | Err _ => simp only [checkedResult, expandTokens, bind_ok]

end seedbed_python.checkpass
