import Proofs.TypeScript.Parser.FullFileWord
import Proofs.TypeScript.Parser.Parse
import Proofs.TypeScript.Lexical.SpaceClass
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma.lexeme

open Spec.TypeScript Full file_text

theorem space_spec (c : Glyph) :
    space c.code ⦃ b => b = pragmaSpace c.view ⦄ := by
  unfold space
  obtain ⟨ws, eq, hw⟩ := seedbed_typescript.parser.file.result_of_spec
    (scanner.space.is_white_space_spec c.code)
  simp only [eq, Std.bind_ok, pragmaSpace, Glyph.view]
  have white : ws = whiteSpaceCodes.contains c.code.val :=
    Bool.eq_iff_iff.mpr (by simpa using hw)
  rw [white]
  split_ifs <;> try split
  all_goals simp_all [lineTerminatorCodes, scanner.space.u32_eq_iff]
  all_goals repeat' apply And.intro
  all_goals first | assumption | decide +kernel

private def p (spaces : Bool) (x : PragmaChar) : Bool := pragmaSpace x == spaces

theorem skip_spec (xs : Slice Glyph) (spaces : Bool) :
    skip_loop xs spaces ⦃ ys => ys.val <:+ xs.val ∧ letters ys = (letters xs).dropWhile (p spaces) ⦄ := by
  unfold skip_loop
  step as ⟨entry, he⟩
  cases entry with
  | none => simp [letters, he]
  | some pair =>
    obtain ⟨x, rest⟩ := pair
    step with space_spec x as ⟨b, hb⟩
    rw [hb]
    split
    · have ne : ¬ p spaces x.view := by simpa [p] using ‹(pragmaSpace x.view != spaces) = true›
      simp [letters, he, ne]
    · have yes : p spaces x.view := by simpa [p] using ‹¬ (pragmaSpace x.view != spaces) = true›
      apply WP.spec_mono (skip_spec rest spaces)
      rintro ys ⟨suf, drop⟩
      rw [he]
      exact ⟨suf.trans (List.suffix_cons _ _), by simpa [letters, he, yes] using drop⟩
termination_by xs.val.length
decreasing_by simp [he]

@[step]
theorem skip_white (xs : Slice Glyph) :
    lexeme.skip xs true ⦃ ys => ys.val <:+ xs.val ∧
      letters ys = (letters xs).dropWhile pragmaSpace ⦄ := by
  have eq : p true = pragmaSpace := by funext x; simp [p]
  simpa [lexeme.skip, eq] using skip_spec xs true

private theorem prefix_of_drop {α} (l : List α) (test : α → Bool) :
    l.take (l.length - (l.dropWhile test).length) = l.takeWhile test := by
  have len := congrArg List.length (List.takeWhile_append_dropWhile (p := test) (l := l))
  rw [List.length_append] at len
  have eq : l.length - (l.dropWhile test).length = (l.takeWhile test).length := by scalar_tac
  rw [eq]
  exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix (l := l) test)).symm

@[step]
theorem label_spec (xs : Slice Glyph) :
    label xs ⦃ key => key.val.length ≤ xs.val.length ∧
      letters key = (letters xs).takeWhile fun c => !pragmaSpace c ⦄ := by
  unfold label
  step with skip_spec xs false as ⟨tail, suf, eq⟩
  have len := suf.length_le
  step as ⟨n, hn⟩
  step as ⟨key, hk, _⟩
  have pn : p false = (fun c => !pragmaSpace c) := by funext c; simp [p]
  constructor
  · simp [hk, List.slice]
  · have hlen : tail.val.length = ((letters xs).dropWhile (p false)).length := by
      rw [← eq]; simp [letters]
    have k : n.val = (letters xs).length - ((letters xs).dropWhile (p false)).length := by
      rw [← hlen]; simp [letters, hn]
    rw [← pn, ← prefix_of_drop, ← k]
    simp [letters, hk, List.slice, List.map_take]

theorem closed_spec (xs : Slice Glyph) :
    closed_loop xs ⦃ b => b = pragmaEnd (letters xs) ⦄ := by
  unfold closed_loop
  step as ⟨entry, he⟩
  cases entry with
  | none => simp [letters, he, pragmaEnd]
  | some pair =>
    obtain ⟨x, rest⟩ := pair
    simp only [lift, Std.bind_ok]
    step as ⟨b, hb⟩
    have eq : b = (x.code.val == 47 && (letters rest).head?.any (fun c => c.code == 62)) := by
      rw [hb, adjusted_false, adjusted_false]
      change ((codes xs).take 2 == [47, 62]) = _
      simp only [codes, letters, he, List.map_cons]
      cases rest.val <;> simp [Glyph.view]
    rw [show letters xs = x.view :: letters rest by simp [letters, he], pragmaEnd]
    simp only [show x.view.code = x.code.val by rfl, ← eq]
    cases b
    · simpa using closed_spec rest
    · simp
termination_by xs.val.length
decreasing_by simp [he]

end seedbed_typescript.parser.full.pragma.lexeme
