import Spec.CSS.Input

namespace Spec.CSS

inductive Kind where
  | bom | whitespace | comment | ident | function | atKeyword | hash | idHash
  | string | badString | url | badUrl | delim | number | percentage | dimension
  | cdo | cdc | colon | semicolon | comma | openParen | closeParen
  | openBracket | closeBracket | openBrace | closeBrace | eof
  deriving DecidableEq, Repr

structure Token where
  kind : Kind
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def eof (size : Nat) : Token := ⟨.eof, size, size⟩

def Token.bytes (src : Source) (t : Token) : Source :=
  (src.drop t.start).take (t.stop - t.start)

def Token.Advances (t : Token) (size p : Nat) : Prop :=
  t.start = p ∧ p < t.stop ∧ t.stop ≤ size ∧ t.kind ≠ .eof

inductive Trace (size : Nat) (scan : Nat → Token) : Nat → List Token → Prop where
  | done : Trace size scan size [eof size]
  | step {p t ts} : t = scan p → t.Advances size p → Trace size scan t.stop ts →
      Trace size scan p (t :: ts)

namespace Trace

variable {size p : Nat} {scan : Nat → Token} {ts us : List Token}

theorem unique (h : Trace size scan p ts) (other : Trace size scan p us) : ts = us := by
  induction h generalizing us with
  | done =>
    cases other with
    | done => rfl
    | step _ ht _ => exact False.elim (Nat.not_lt_of_ge ht.2.2.1 ht.2.1)
  | step eq ht _ ih =>
    cases other with
    | done => exact False.elim (Nat.not_lt_of_ge ht.2.2.1 ht.2.1)
    | step eq' _ rest =>
      cases eq.trans eq'.symm
      rw [ih rest]

theorem exact_iff (h : Trace size scan p ts) : ts = us ↔ Trace size scan p us :=
  ⟨fun eq => eq ▸ h, h.unique⟩

theorem total (advance : ∀ i, i < size → (scan i).Advances size i) {p : Nat} (hp : p ≤ size) :
    ∃ xs, Trace size scan p xs := by
  rcases Nat.eq_or_lt_of_le hp with rfl | lt
  · exact ⟨_, .done⟩
  · have hs := advance p lt
    obtain ⟨xs, rest⟩ := total advance (p := (scan p).stop) hs.2.2.1
    exact ⟨scan p :: xs, .step rfl hs rest⟩
termination_by size - p
decreasing_by exact Nat.sub_lt_sub_left lt hs.2.1

theorem final_eof (h : Trace size scan p ts) :
    ∃ body, ts = body ++ [eof size] ∧ ∀ t ∈ body, t.kind ≠ .eof := by
  induction h with
  | done => exact ⟨[], rfl, by simp⟩
  | @step p t ts _ ht _ ih =>
    obtain ⟨body, rfl, hn⟩ := ih
    refine ⟨t :: body, rfl, ?_⟩
    exact List.forall_mem_cons.mpr ⟨ht.2.2.2, hn⟩

theorem length_bound (h : Trace size scan p ts) : p + ts.length ≤ size + 1 := by
  induction h with
  | done => exact Nat.le_refl _
  | @step p t ts _ ht _ ih =>
    rw [List.length_cons, Nat.add_comm ts.length, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right ht.2.1 _) ih

theorem rebuild {src : Source} (h : Trace src.length scan p ts) :
    ts.flatMap (Token.bytes src) = src.drop p := by
  induction h with
  | done => simp [Token.bytes, eof]
  | @step p t ts _ ht _ ih =>
    rw [List.flatMap_cons, ih, Token.bytes, ht.1]
    have hd : (src.drop p).drop (t.stop - p) = src.drop t.stop := by
      rw [List.drop_drop, Nat.add_sub_of_le (Nat.le_of_lt ht.2.1)]
    rw [← hd, List.take_append_drop]

theorem lossless {src : Source} (h : Trace src.length scan 0 ts) :
    ts.flatMap (Token.bytes src) = src := by
  rw [h.rebuild, List.drop_zero]

end Trace

example : Trace 0 (fun _ => eof 0) 0 [eof 0] := .done

example : Trace 3 (fun p => ⟨.bom, p, p + 3⟩) 0 [⟨.bom, 0, 3⟩, eof 3] :=
  .step rfl ⟨rfl, by decide, by decide, by decide⟩ .done

end Spec.CSS
