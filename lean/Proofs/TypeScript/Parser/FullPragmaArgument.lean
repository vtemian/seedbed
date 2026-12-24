import Proofs.TypeScript.Parser.FullPragmaName
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma.lexeme

open Spec.TypeScript file_text

private theorem quoted_spec (xs : Slice Glyph) (quote : Glyph) (safe : quote.start.val < Usize.max) :
    quoted_loop xs quote ⦃ r => r.map specSpan =
      ((letters xs).find? fun c => c.code == quote.code.val).map
        (fun endQuote => ⟨quote.start.val + 1, endQuote.start⟩) ⦄ := by
  unfold quoted_loop
  step as ⟨entry, he⟩
  cases entry with
  | none => simp [letters, he]
  | some pair =>
    obtain ⟨x, ys⟩ := pair
    rw [cons he, List.find?_cons]
    by_cases same : x.code.val = quote.code.val
    · simp [Glyph.view, scanner.space.u32_eq_iff, same]
      step as ⟨p, hp⟩
      simp [specSpan, hp]
    · simpa [Glyph.view, scanner.space.u32_eq_iff, same, beq_eq_false_iff_ne.mpr same] using
        quoted_spec ys quote safe
termination_by xs.val.length
decreasing_by simp [he]

private theorem safe_sub {xs ys : Slice Glyph} (safe : Safe xs.val) (suf : ys.val <:+ xs.val) :
    Safe ys.val := fun c h => safe c (suf.subset h)

theorem at_spec (xs : Slice Glyph) (key : Slice U8) (s : String) (hk : Key key s)
    (safe : Safe xs.val) :
    argument_at xs key ⦃ r => r.map specSpan = Full.argumentAt s (letters xs) ⦄ := by
  have len : key.val.length = s.length := by simpa [specSource, String.length_toList] using congrArg List.length hk
  rw [argument_at, part_eq xs hk, Std.bind_ok, Full.argumentAt]
  cases hh : Full.pragmaWord ((letters xs).take s.length) s with
  | false => simp [guard]
  | true =>
    simp only [guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    step as ⟨rest, hr⟩
    step as ⟨ys, suf, hs⟩
    change rest.val = xs.val.drop key.val.length at hr
    rw [← len, ← bytes_drop hr, ← hs]
    have ySafe := safe_sub (xs := rest) (ys := ys)
      (safe_sub (xs := xs) safe (by rw [hr]; exact List.drop_suffix _ _)) suf
    step as ⟨entry, he⟩
    cases entry with
    | none => simp [letters, he]
    | some pair =>
      obtain ⟨equal, after⟩ := pair
      rw [cons he]
      by_cases accept : equal.code.val = 61
      case neg => simp [Glyph.view, accept]
      simp [Glyph.view, accept]
      have safeAfter : Safe after.val := safe_sub ySafe (by rw [he]; exact List.suffix_cons _ _)
      step as ⟨zs, tail, hz⟩
      rw [← hz]
      step as ⟨q, hq⟩
      cases q with
      | none => simp [letters, hq]
      | some pair =>
        obtain ⟨quote, value⟩ := pair
        have qSafe := safe_sub safeAfter tail quote (by rw [hq]; simp)
        rw [cons hq]
        have close := quoted_spec value quote qSafe
        by_cases hit : quote.code = 34#u32 ∨ quote.code = 39#u32
        · rcases hit with h | h <;> simpa [h, quoted, guard, Glyph.view, Option.map_eq_bind] using close
        · have invalid : ¬(quote.view.code = 34 ∨ quote.view.code = 39) := by
            simpa [Glyph.view, scanner.space.u32_eq_iff] using hit
          simp [not_or.mp hit, invalid]

private theorem find_spec (xs : Slice Glyph) (key : Slice U8) (s : String) (hk : Key key s)
    (safe : Safe xs.val) :
    find_loop xs key ⦃ r => r.map specSpan = Full.findArgument s (letters xs) ⦄ := by
  unfold find_loop
  step as ⟨pair, hp⟩
  cases pair with
  | none => simp [letters, hp, Full.findArgument]
  | some pair =>
    obtain ⟨c, ys⟩ := pair
    rw [cons hp, Full.findArgument]
    have restSafe := safe_sub safe (ys := ys) (by rw [hp]; exact List.suffix_cons _ _)
    have rest := find_spec ys key s hk restSafe
    step with space_spec c as ⟨b, he⟩
    rw [he]
    split
    · step with at_spec ys key s hk restSafe as ⟨item, eq⟩
      rw [← eq]
      cases item with
      | none => simpa [core.option.Option.is_some] using rest
      | some => simp
    · exact rest
termination_by xs.val.length
decreasing_by simp [hp]

structure Line (src : Source) (item : token.Trivia) (xs : Slice Glyph) : Prop where
  kind : (specTrivia item).kind = .lineComment
  high : item.span.stop.val ≤ src.length
  safe : Safe xs.val
  same : letters xs = Full.pragmaText src (specTrivia item)

theorem argument_spec {src : Source} {item : token.Trivia} {xs : Slice Glyph}
    (line : Line src item xs) (s : String) (key : Slice U8) (hk : Key key s) :
    argument xs item.span key ⦃ r =>
      r.map specSpan = Full.pragmaArgument src (specTrivia item) s ⦄ := by
  rw [argument, Full.pragmaArgument, line.kind, ← line.same]
  step with find_spec xs key s hk line.safe as ⟨found, hf⟩
  rw [← hf]
  have hi := line.high
  cases found with
  | none => simp [guard]
  | some span =>
    simp only [guard, Option.map_some, beq_self_eq_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, specTrivia, specSpan]
    split_ifs <;> simp [specSpan] <;> simp_all <;> try scalar_tac
    · rename_i h
      have inside := of_decide_eq_true h.2.1
      scalar_tac
    · rename_i h
      have inside := of_decide_eq_true h.1
      scalar_tac

end seedbed_typescript.parser.full.pragma.lexeme
