import Proofs.Rust.Collect
import Proofs.Rust.Terminal
open Aeneas Aeneas.Std Result

namespace seedbed_rust.parser

open Spec.Rust

def specFunction (f : InitialFunction) : Initial.Function :=
  ⟨terminal.specSpan f.keyword, terminal.specSpan f.name, terminal.specSpan f.parameters,
    terminal.specSpan f.body⟩

def specFile (f : InitialFile) : Initial.File :=
  ⟨cursor.specTokens (alloc.vec.Vec.deref f.tokens), specFunction f.item, terminal.specSpan f.eof⟩

def specParse : core.result.Result InitialFile terminal.InitialError → Except Initial.Error Initial.File
  | .Ok f => .ok (specFile f)
  | .Err e => .error (terminal.specError e)

@[step]
theorem InitialFunction.span_spec (f : InitialFunction) :
    InitialFunction.span f ⦃ r => terminal.specSpan r = Initial.Function.span (specFunction f) ⦄ := by
  rw [InitialFunction.span, WP.spec_ok]
  rfl

@[step]
theorem InitialFile.span_spec (f : InitialFile) :
    InitialFile.span f ⦃ r => terminal.specSpan r = Initial.File.span (specFile f) ⦄ := by
  rw [InitialFile.span, WP.spec_ok]
  rfl

@[step]
theorem parse_initial_spec (src : Slice U8) (limit : Usize) :
    parse_initial src limit ⦃ r =>
      specParse r = Initial.parseInitial (specSource src) Usize.max limit.val ⦄ := by
  unfold parse_initial Initial.parseInitial
  step as ⟨result, hr⟩
  rw [← hr]
  cases result with
  | Err e =>
    rw [WP.spec_ok]
    rfl
  | Ok ts =>
    have ht : stream.specOutput (.Ok ts) =
        .ok (cursor.specTokens (alloc.vec.Vec.deref ts)) := by
      simp [stream.specOutput, stream.compact, cursor.specTokens, Except.map, alloc.vec.Vec.deref]
    rw [ht]
    simp only [Initial.grammar, Initial.readSequence]
    iterate 7
      step as ⟨entry, hd, _⟩
      simp only [terminal.specWant] at hd
      rw [← hd]
      rcases entry with ⟨s, next⟩ | e
      case Err =>
        simp [terminal.specReply, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          specParse, Except.map]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, terminal.specReply]
    exact (WP.spec_ok _).mpr rfl

theorem parse_initial_outcome (src : Slice U8) (limit : Usize) :
    parse_initial src limit ⦃ r =>
      let bytes := specSource src
      match r with
      | .Err (.Lexical e) => tokenizeInitial bytes Usize.max limit.val = .error (token.specError e)
      | .Err (.Expected _ s) => s.start.val ≤ s.stop.val ∧ s.stop.val ≤ bytes.length
      | .Err .InvalidStream => False
      | .Ok f =>
        let tokens := (specFile f).tokens
        let visible := visibleSuffix tokens 0
        Partition bytes.length 0 tokens ∧ tokens.flatMap (Token.bytes bytes) = bytes ∧
          Initial.Reading bytes Initial.grammar visible (.ok (visible.map Token.span)) ⦄ := by
  apply WP.spec_mono (parse_initial_spec src limit)
  intro r hr
  have h := Initial.parseInitial_result (specSource src) Usize.max limit.val
  rw [← hr] at h
  cases r with
  | Err e => cases e <;> exact h
  | Ok f =>
    simp only [specParse] at h
    exact ⟨h.1, by simpa using h.1.rebuild, h.2⟩

end seedbed_rust.parser
