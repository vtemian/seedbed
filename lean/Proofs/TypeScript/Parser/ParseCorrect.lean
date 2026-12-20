import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

def FileRoom (src : Slice U8) (mode : token.Mode) : Prop :=
  ∀ s r out, Parser.empty mode = ok s → run_file src s MAX_DEPTH = ok (r, out) →
    out.arena.nodes.val.length ≤ U32.max ∧ out.log.slots.val.length < Usize.max

theorem parse_total (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max) :
    ∃ r, parse src mode = ok r ∧ ParsePost src mode r :=
  result_of_spec (parse_spec src mode h32)

theorem parse_file_limits (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max) :
    parse src mode ⦃ r =>
      (r = .Err .TooLarge → CapacityLimit src mode) ∧
      (r = .Err .Exhausted →
        Initial.parse (specSource src) (specMode mode) MAX_DEPTH.val = .fail .exhausted ∧
        MAX_DEPTH.val < fuel (specSource src)) ⦄ := by
  apply WP.spec_mono (parse_spec src mode h32)
  intro r h
  constructor
  · rintro rfl
    exact h
  rintro rfl
  change Initial.parse _ _ _ = .fail .exhausted at h
  refine ⟨h, Nat.lt_of_not_ge ?_⟩
  intro hd
  have hf := fuel_enough (specSource src) (specMode mode) _ hd
  rw [h] at hf
  exact hf

theorem parse_at_depth (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max)
    (room : FileRoom src mode) :
    parse src mode ⦃ r => FileResult (specSource src)
      (Initial.parse (specSource src) (specMode mode) MAX_DEPTH.val) r ⦄ := by
  apply WP.spec_mono (parse_spec src mode h32)
  intro r h
  cases r with
  | Ok => exact h
  | Err err =>
    cases err with
    | TooLarge =>
      obtain ⟨s, out, hs, ho, ha | hl⟩ := h
      · exact False.elim (Nat.not_lt_of_ge (room s _ out hs ho).1 ha)
      have empty := Parser.parser_empty_spec mode
      rw [hs, WP.spec_ok] at empty
      have valid := run_file_spec src s MAX_DEPTH empty.2.1 h32
      rw [ho, WP.spec_ok] at valid
      have live : out.log.live.val ≤ out.log.slots.val.length := valid.2.1
      exact False.elim (Nat.not_lt_of_ge (hl ▸ live) (room s _ out hs ho).2)
    | Miss | Exhausted | SyntaxError _ | Lexical _ => exact h

theorem parse_file_correct (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max)
    (room : FileRoom src mode)
    (depth : Initial.parse (specSource src) (specMode mode) MAX_DEPTH.val ≠ .fail .exhausted) :
    parse src mode ⦃ r =>
      FileResult (specSource src) (parseFile (specSource src) (specMode mode)) r ⦄ := by
  have h := parse_at_depth src mode h32 room
  rw [(parse_outcome _ _ _).resolve_left depth] at h
  exact h

theorem parse_file_with_fuel (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max)
    (room : FileRoom src mode) (depth : fuel (specSource src) ≤ MAX_DEPTH.val) :
    parse src mode ⦃ r =>
      FileResult (specSource src) (parseFile (specSource src) (specMode mode)) r ⦄ := by
  apply parse_file_correct src mode h32 room
  intro he
  have hf := fuel_enough (specSource src) (specMode mode) _ depth
  rw [he] at hf
  exact hf

end seedbed_typescript.parser.file
