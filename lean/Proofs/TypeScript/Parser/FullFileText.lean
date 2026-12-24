import Proofs.TypeScript.Lexical.Validate
import Spec.TypeScript.Full.PragmaLexeme
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_text

open Spec.TypeScript

def Glyph.view (x : Glyph) : Full.PragmaChar := ⟨x.code.val, x.start.val⟩

abbrev letters (xs : Slice Glyph) := xs.val.map Glyph.view

abbrev codes (xs : Slice Glyph) := (letters xs).map Full.PragmaChar.code

def Safe (xs : List Glyph) : Prop := ∀ c ∈ xs, c.start.val < Usize.max

def convert (path : Bool) (c : Full.PragmaChar) : Full.PragmaChar :=
  if path && c.code == 92 then ⟨47, c.start⟩ else c

def decodeView (src : Source) (offset pos : Nat) (path : Bool) :=
  (Full.pragmaChars (offset + pos) (Spec.Lexical.characters (src.drop pos))).map (convert path)

@[step]
theorem normal_spec (x : U32) (path : Bool) :
    normal x path ⦃ n => ∀ off : Usize, (Glyph.view ⟨n, off⟩) = convert path ⟨x.val, off.val⟩ ⦄ := by
  cases path <;> simp [normal, convert, Glyph.view]
  split_ifs <;> simp <;> scalar_tac

private theorem decode_loop_spec (src : Slice U8) (off : Usize) (path : Bool)
    (out : alloc.vec.Vec Glyph) (pos : Usize)
    (fit : off.val + (specSource src).length ≤ Usize.max) (small : out.val.length ≤ pos.val) :
    decode_loop pos src off path out ⦃ xs => (Safe out.val → Safe xs.val) ∧ xs.val.map Glyph.view =
      out.val.map Glyph.view ++ decodeView (specSource src) off.val pos.val path ⦄ := by
  unfold decode_loop
  step as ⟨entry, hs⟩
  cases entry with
  | none =>
    have empty := Spec.Lexical.characters_of_decode_none ((specSource src).drop pos.val) hs.symm
    simp [decodeView, empty, Full.pragmaChars]
  | some pair =>
    obtain ⟨x, width⟩ := pair
    have read : utf8Sequence (specSource src) pos.val = some (x.val, width.val) := hs.symm
    have seq := Spec.Lexical.characters_of_decode _ _ _ read
    obtain ⟨lo, _, hi⟩ := utf8Sequence_bounds read
    have room : out.val.length < Usize.max := by scalar_tac
    step as ⟨n, hn⟩
    step as ⟨p, hp⟩
    step with alloc.vec.Vec.push_spec out ⟨n, p⟩ room as ⟨acc, ha⟩
    step as ⟨next, he⟩
    have small' : acc.val.length ≤ next.val := by rw [ha]; simp; scalar_tac
    apply WP.spec_mono (decode_loop_spec src off path acc next fit small')
    intro xs hx
    refine ⟨fun safe => hx.1 ?_, ?_⟩
    · have hp' : p.val < Usize.max := by scalar_tac
      rw [ha]
      intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact safe c h
      rw [List.mem_singleton.mp h]
      exact hp'
    have eq : Glyph.view ⟨n, p⟩ = convert path ⟨x.val, off.val + pos.val⟩ := by
      simpa only [hp] using hn p
    simp only [hx.2, ha, decodeView, seq, Full.pragmaChars, List.map_append, List.map_cons,
      List.map_nil, eq, he, List.drop_drop, Nat.add_assoc, List.append_assoc, List.cons_append,
      List.nil_append]
termination_by (specSource src).length - pos.val
decreasing_by scalar_decr_tac

theorem units_spec (src : Slice U8) (span : text.Span) (path : Bool)
    (lo : span.start.val ≤ span.stop.val) (hi : span.stop.val ≤ (specSource src).length) :
    units src span path ⦃ xs => Safe xs.val ∧ xs.val.map Glyph.view =
      (Full.pragmaChars span.start.val (Spec.Lexical.characters ((specSpan span).bytes (specSource src)))).map
        (convert path) ⦄ := by
  simp only [specSource, List.length_map] at hi
  unfold units
  step as ⟨bytes, hb, _⟩
  have sliced : specSource bytes = (specSpan span).bytes (specSource src) := by
    simp only [specSource, hb, List.slice, specSpan, Span.bytes, List.map_take, List.map_drop]
  have fit : span.start.val + (specSource bytes).length ≤ Usize.max := by
    rw [sliced]
    simp only [Span.bytes, specSpan, List.length_take, List.length_drop]
    scalar_tac
  unfold decode
  apply WP.spec_mono (decode_loop_spec bytes span.start path _ _ fit (Nat.zero_le _))
  intro xs h
  exact ⟨h.1 (by simp [Safe]), by simpa [decodeView, sliced] using h.2⟩

@[step]
theorem split_spec (xs : Slice Glyph) :
    file_text.split xs ⦃ pair =>
      match pair with
      | none => xs.val = []
      | some (c, rest) => xs.val = c :: rest.val ⦄ := by
  unfold file_text.split
  simp only [core.slice.Slice.is_empty, Std.bind_ok]
  split
  · rw [WP.spec_ok]
    exact List.eq_nil_of_length_eq_zero (by scalar_tac)
  · have h : 0 < xs.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨ys, eq, _⟩
    rw [eq, hx, List.slice, List.take_of_length_le (by simp)]
    exact List.drop_eq_getElem_cons h

@[step]
theorem drop_units_spec (xs : Slice Glyph) (n : Usize) :
    drop_units xs n ⦃ ys => ys.val = xs.val.drop n.val ⦄ := by
  unfold drop_units
  dsimp only
  split
  · step as ⟨ys, eq, _⟩
    simp only [eq, List.slice, List.drop_eq_nil_of_le (by scalar_tac : xs.val.length ≤ n.val)]
    simp
  · step as ⟨ys, eq, _⟩
    rw [eq, List.slice, List.take_of_length_le (by simp)]

end seedbed_typescript.parser.full.file_text
