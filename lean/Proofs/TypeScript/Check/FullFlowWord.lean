import Proofs.TypeScript.Parser.FullCheckRoles
import Proofs.TypeScript.Parser.TokenEq
import Proofs.TypeScript.Lexical.Scan
import Spec.TypeScript.Full.CheckAbruptRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.flow

open Spec.TypeScript
open parser.full.source_file

theorem word_spec (src : Slice U8) (x : SourceFile) (pos : Usize) (k : token.TokenKind)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    word src x pos k ⦃ r => r.map specSpan =
      Full.AbruptCheck.word env pos.val (specTokenKind k) ⦄ := by
  rw [word, SourceFile.kind, Std.bind_ok]
  apply WP.spec_bind (parser.full.file.mode_spec x.source_kind)
  intro mode hm
  apply WP.spec_bind (scanner.scan_correct src pos .Normal mode)
  intro result read
  simp only [specGoal] at read
  simp only [Full.AbruptCheck.word, bytes, ← kind, hm, ← read]
  cases result with
  | Err => exact (WP.spec_ok _).mpr rfl
  | Ok tok =>
    by_cases same : specTokenKind tok.kind = specTokenKind k
    · simp [specScan, specToken, parser.kind_eq, same, Std.bind_ok, WP.spec_ok]
    · simp [specScan, specToken, parser.kind_eq, same, Std.bind_ok, WP.spec_ok]

theorem default_range_spec (src : Slice U8) (x : SourceFile) (pos : Usize)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    default_range src x pos ⦃ r => r.map specSpan = Full.AbruptCheck.defaultRange env pos.val ⦄ := by
  rw [default_range, Full.AbruptCheck.defaultRange]
  apply WP.spec_bind (word_spec src x pos .KwDefault env bytes kind)
  intro kw left
  change kw.map specSpan = Full.AbruptCheck.word env pos.val .kwDefault at left
  rw [← left]
  cases kw with
  | none => exact (WP.spec_ok _).mpr rfl
  | some a =>
    apply WP.spec_bind (word_spec src x a.stop .Colon env bytes kind)
    intro endOfClause right
    change endOfClause.map specSpan = Full.AbruptCheck.word env a.stop.val .colon at right
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, specSpan, ← right]
    cases endOfClause <;> exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.flow
