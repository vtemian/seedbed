import Proofs.TypeScript.Parser.FullKeyStream
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_keys

open Spec.TypeScript

private def Part (src : Slice U8) (xs : List Nat) : Option (U32 × Piece) → Prop
  | none => xs = []
  | some (head, tail) => xs = head.val :: tail.view src

private theorem pop_spec (src : Slice U8) (p : Piece) :
    pop src p ⦃ r => Part src (p.view src) r ⦄ := by
  cases p with
  | Empty | One | Two => exact (WP.spec_ok _).mpr rfl
  | Raw s =>
    rw [pop]
    split
    · apply WP.spec_bind (source.read_byte_spec src s.start)
      intro got eq
      cases got with
      | none =>
        have past : (specSource src).length ≤ s.start.val := by
          by_contra h
          have lt := Nat.lt_of_not_ge h
          simp [readByte, lt] at eq
        simp [Part, Piece.view, specSpan, Span.bytes, List.drop_eq_nil_of_le past]
      | some b =>
        have lt : s.start.val < (specSource src).length := by
          by_contra h
          simp [readByte, List.getElem?_eq_none (Nat.le_of_not_gt h)] at eq
        simp [readByte, lt, specByteStep] at eq
        obtain ⟨byte, advance⟩ := eq
        have width : s.stop.val - s.start.val = s.stop.val - b.next.val + 1 := by scalar_tac
        have cast := core.convert.num.FromU32U8.from_val_eq b.value
        simp only [Part, Piece.view, lift, Std.bind_ok, WP.spec_ok, cast, specSpan, Span.bytes, width]
        rw [List.drop_eq_getElem_cons lt, List.take_succ_cons]
        rw [← byte, advance]
    · simp [Part, Piece.view, specSpan, Span.bytes,
        show s.stop.val - s.start.val = 0 by scalar_tac]

inductive Took (src : Slice U8) : List Nat → Option (U32 × Key) → Prop
  | done : Took src [] none
  | more {xs} {u : U32} {k : Key} : Key.Reads src k xs → Took src (u.val :: xs) (some (u, k))

private theorem take_steps {src : Slice U8} {form : Form} {pos stop : Usize} {xs : List Nat}
    (h : Steps src form stop pos xs) (p : Piece) :
    take src ⟨form, pos, stop, p⟩ ⦃ r => Took src (p.view src ++ xs) r ⦄ := by
  induction h generalizing p with
  | done =>
    rw [take, take_loop.eq_def]
    apply WP.spec_bind (pop_spec src p)
    intro got head
    rcases got with _ | ⟨u, tail⟩
    · simp only [Part] at head
      rw [head]
      simp only [List.append_nil, ↓reduceIte]
      exact (WP.spec_ok _).mpr .done
    · simp only [Part] at head
      rw [head]
      exact (WP.spec_ok _).mpr (.more ⟨_, .done, rfl⟩)
  | @more pos chunk next rest hr lo hi tail ih =>
    rw [take, take_loop.eq_def]
    apply WP.spec_bind (pop_spec src p)
    intro got head
    rcases got with _ | ⟨u, remain⟩
    · simp only [Part] at head
      have ne : pos ≠ stop := by scalar_tac
      simp only [ne, head, List.nil_append, ↓reduceIte, hr, Std.bind_ok]
      exact ih chunk
    · simp only [Part] at head
      rw [head]
      exact (WP.spec_ok _).mpr (.more ⟨_, .more hr lo hi tail, rfl⟩)

theorem take_spec {src : Slice U8} {k : Key} {xs : List Nat}
    (h : k.Reads src xs) : take src k ⦃ r => Took src xs r ⦄ := by
  obtain ⟨_, steps, rfl⟩ := h
  exact take_steps steps k.pending

end seedbed_typescript.parser.full.check_keys
