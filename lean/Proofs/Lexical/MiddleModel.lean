import Proofs.Lexical.MiddleCases

namespace Proofs.Lexical.Middles

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re Proofs.Lexical.Strings

def outcome (m : Middle) (i : Nat) (w : List Nat) (n : Nat) : Except LexError Nat :=
  match not_utf8 (w.take n), middle_refusal m (i + n) (w.drop n) with
  | some k, _ => .error (.UnexpectedByte (i + k))
  | none, some e => .error e
  | none, none => .ok (i + n)

def scan (m : Middle) (s : List Nat) (i : Nat) (named : Bool) : Except LexError Nat :=
  outcome m i (s.drop i) (text_from m named (s.drop i))

theorem middle_token_stop (m : Middle) (s : List Nat) (i : Nat) :
    (middle_token m s i).map Spec.Tok.stop = scan m s i false := by
  unfold middle_token scan outcome text_from middle_length
  dsimp only
  cases not_utf8 ((s.drop i).take (middle_length.go m (s.drop i).length false (s.drop i))) <;>
    cases middle_refusal m (i + middle_length.go m (s.drop i).length false (s.drop i))
      ((s.drop i).drop (middle_length.go m (s.drop i).length false (s.drop i))) <;> rfl

def Clean (u : List Nat) : Prop := ∀ x, not_utf8 (u ++ x) = (not_utf8 x).map (· + u.length)

theorem clean_ascii (c : Nat) (hc : c < 128) : Clean [c] := fun x => by
  have := held_cons false c x hc
  simpa [held] using this

theorem clean_append (u v : List Nat) (hu : Clean u) (hv : Clean v) : Clean (u ++ v) := fun x => by
  rw [List.append_assoc, hu, hv, Option.map_map, List.length_append]
  congr 1
  funext y
  simp only [Function.comp]
  scalar_tac

theorem clean_cons (c : Nat) (hc : c < 128) (u : List Nat) (hu : Clean u) : Clean (c :: u) :=
  clean_append [c] u (clean_ascii c hc) hu

theorem clean_decode (v : List Nat) (ch n : Nat) (hd : decode v = some (ch, n)) :
    Clean (v.take n) := by
  obtain ⟨hs, ⟨rest, rfl⟩, rfl⟩ := (decode_eq_some v ch n).1 hd
  intro x
  rw [List.take_left, not_utf8_decode (utf8 ch ++ x) ch _
    ((decode_eq_some _ _ _).2 ⟨hs, List.prefix_append _ _, rfl⟩), List.drop_left]

theorem decode_high (v : List Nat) (ch n : Nat) (hd : decode v = some (ch, n))
    (hh : 128 ≤ v.getD 0 0) : ∀ c ∈ v.take n, 128 ≤ c := by
  obtain ⟨hs, ⟨rest, rfl⟩, rfl⟩ := (decode_eq_some v ch n).1 hd
  rw [List.take_left]
  apply utf8_high ch
  rcases Nat.lt_or_ge ch 128 with h | h
  · have e : utf8 ch = [ch] := by simp only [utf8, h, ↓reduceIte]
    rw [e] at hh
    simp only [List.cons_append, List.getD_cons_zero] at hh
    scalar_tac
  · exact h

theorem not_utf8_nil : not_utf8 [] = none := by
  simp [not_utf8, characters, characters.go]

theorem getD_of_drop (s : List Nat) (p i : Nat) : (s.drop p).getD i 0 = s.getD (p + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem drop_split (s : List Nat) (p k : Nat) : (s.drop p).take k ++ s.drop (p + k) = s.drop p := by
  rw [← List.drop_drop, List.take_append_drop]

theorem take_len (s : List Nat) (p k : Nat) (h : p + k ≤ s.length) : ((s.drop p).take k).length = k := by
  simp only [List.length_take, List.length_drop]
  scalar_tac

theorem outcome_shift (m : Middle) (i n : Nat) (u v : List Nat) (hu : Clean u) :
    outcome m i (u ++ v) (n + u.length) = outcome m (i + u.length) v n := by
  unfold outcome
  rw [take_app, hu, Nat.add_comm n u.length, List.drop_append,
    List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left,
    ← Nat.add_assoc]
  rcases not_utf8 (v.take n) with _ | k
  · cases middle_refusal m (i + u.length + n) (v.drop n) <;> rfl
  · exact err_eq (by scalar_tac)

theorem scan_advance (m : Middle) (s : List Nat) (i k : Nat) (named named' : Bool)
    (hc : Clean ((s.drop i).take k)) (hk : i + k ≤ s.length)
    (ht : text_from m named (s.drop i) = text_from m named' (s.drop (i + k)) + k) :
    scan m s i named = scan m s (i + k) named' := by
  have h := outcome_shift m i (text_from m named' (s.drop (i + k))) _ (s.drop (i + k)) hc
  rw [take_len s i k hk, drop_split] at h
  unfold scan
  rw [ht]
  exact h

theorem scan_stop (m : Middle) (s : List Nat) (i : Nat) (named : Bool)
    (ht : text_from m named (s.drop i) = 0) :
    scan m s i named = match middle_refusal m i (s.drop i) with
      | some e => .error e
      | none => .ok i := by
  unfold scan outcome
  rw [ht, List.take_zero, List.drop_zero, Nat.add_zero, not_utf8_nil]
  cases middle_refusal m i (s.drop i) <;> rfl

theorem outcome_bad (m : Middle) (i n : Nat) (v : List Nat) (hd : decode v = none) (hv : v ≠ [])
    (hn : 1 ≤ n) : outcome m i v n = .error (.UnexpectedByte i) := by
  have h := held_text_bad v n hd hn hv
  simp only [held, Bool.false_eq_true, ↓reduceIte] at h
  unfold outcome
  rw [h]
  rfl

theorem text_run (m : Middle) (hq : QuoteOk m) (named : Bool) (s : List Nat) (p k : Nat)
    (hk : p + k ≤ s.length) (hall : ∀ c ∈ (s.drop p).take k, 128 ≤ c) :
    text_from m named (s.drop p) = text_from m named (s.drop (p + k)) + k := by
  have := text_high m hq named _ (s.drop (p + k)) hall
  rw [take_len s p k hk, drop_split] at this
  exact this

def CAdv (m : Middle) (s : List Nat) (lo p : Nat) (named : Bool) : Except LexError Nat → Prop
  | .ok e => lo < e ∧ e ≤ s.length ∧ scan m s p named = scan m s e named
  | .error x => scan m s p named = .error x

theorem plain_cadv (m : Middle) (hq : QuoteOk m) (s : List Nat) (p : Nat) (named : Bool)
    (hp : p < s.length) (h92 : s.getD p 0 ≠ 92) (h10 : s.getD p 0 ≠ 10) (h13 : s.getD p 0 ≠ 13)
    (h123 : s.getD p 0 ≠ 123) (h125 : s.getD p 0 ≠ 125)
    (hqp : (f_quote m.string).isPrefixOf (s.drop p) = false) :
    CAdv m s p p named (cend false s p) := by
  have hd := drop_getD_cons s p hp
  have ht : text_from m named (s.drop p) = text_from m named (s.drop (p + 1)) + 1 := by
    rw [hd]
    exact plain_text m named _ _ h92 h10 h13 h123 h125 (by rw [← hd]; exact hqp)
  unfold cend
  simp only [h13, false_and, ↓reduceIte, Bool.false_eq_true]
  split
  · rename_i hlt
    simp only [CAdv]
    refine ⟨by scalar_tac, by scalar_tac, scan_advance m s p 1 named named ?_ (by scalar_tac) ht⟩
    rw [hd, List.take_succ_cons, List.take_zero]
    exact clean_ascii _ hlt
  · rename_i hge
    split
    · rename_i hdec
      simp only [CAdv]
      unfold scan
      rw [ht]
      exact outcome_bad m p _ _ hdec (by rw [hd]; exact List.cons_ne_nil _ _) (by scalar_tac)
    · rename_i ch n hdec
      obtain ⟨hn1, _, hn3⟩ := decode_width _ _ _ hdec
      rw [List.length_drop] at hn3
      simp only [CAdv]
      refine ⟨by scalar_tac, by scalar_tac, scan_advance m s p n named named
        (clean_decode _ _ _ hdec) (by scalar_tac) ?_⟩
      exact text_run m hq named s p n (by scalar_tac)
        (decode_high _ ch n hdec (by rw [getD_of_drop, Nat.add_zero]; scalar_tac))

theorem newline_cadv (m : Middle) (hq : QuoteOk m) (htr : m.string.quote.triple = true)
    (s : List Nat) (p : Nat) (named : Bool) (hp : p < s.length)
    (hl : s.getD p 0 = 10 ∨ s.getD p 0 = 13) :
    CAdv m s p p named (cend false s p) := by
  have hd := drop_getD_cons s p hp
  unfold cend
  split
  · rename_i h
    obtain ⟨h13, h10⟩ := h
    have hp1 : p + 1 < s.length := lt_of_getD_ne s (p + 1) (by rw [h10]; decide)
    have hd1 := drop_getD_cons s (p + 1) hp1
    simp only [CAdv]
    refine ⟨by scalar_tac, by scalar_tac, scan_advance m s p 2 named named ?_ (by scalar_tac) ?_⟩
    · rw [hd, hd1, h13, h10]
      simp only [List.take_succ_cons, List.take_zero]
      exact clean_cons 13 (by decide) _ (clean_ascii 10 (by decide))
    · rw [hd, hd1, h13, h10, newline_text m hq htr named 13 _ 2 (Or.inr rfl) (newline_crlf _)]
      rfl
  · rename_i h
    have hlt : s.getD p 0 < 128 := by rcases hl with e | e <;> rw [e] <;> decide
    simp only [hlt, ↓reduceIte, CAdv]
    refine ⟨by scalar_tac, by scalar_tac, scan_advance m s p 1 named named ?_ (by scalar_tac) ?_⟩
    · rw [hd, List.take_succ_cons, List.take_zero]
      exact clean_ascii _ hlt
    · have hk : newline.longest (s.getD p 0 :: s.drop (p + 1)) = some 1 := by
        apply newline_one
        rcases hl with e | e
        · exact Or.inl e
        · refine Or.inr ⟨e, ?_⟩
          rw [getD_of_drop]
          exact fun h10 => h ⟨e, h10⟩
      rw [hd, newline_text m hq htr named _ _ 1 hl hk]
      rfl

theorem esc_end_scan (m : Middle) (hq : QuoteOk m) (s : List Nat) (p : Nat) (named : Bool)
    (hp : p < s.length) (hend : s.length ≤ p + 1) (h92 : s.getD p 0 = 92) :
    scan m s p named = .error (.UnexpectedByte m.string.opening) := by
  have hd := drop_getD_cons s p hp
  have hnil : s.drop (p + 1) = [] := List.drop_eq_nil_of_le hend
  rw [hnil, h92] at hd
  have he := ends_other m hq 92 [] (ne_quote m hq 92 (by decide) (by decide)) (by decide) (by decide)
  have hn : FSTRING_MIDDLE m [92] = none := by
    simp [FSTRING_MIDDLE, middle_character, middle_escape, doubled_brace, middle_newline, is_backslash,
      starts_esc_open, starts_esc_close, starts_esc_named, named_escape, starts_open2, starts_close2,
      esc_alone, newline_none 92 [] (by decide) (by decide)]
  have ht : text_from m named (s.drop p) = 0 := by
    rw [hd]
    exact text_none m named _ (by simp [starts_close]) he hn
  rw [scan_stop m s p named ht, hd]
  simp [middle_refusal, he, starts_close, line_end_eq]

theorem esc_brace_scan (m : Middle) (hq : QuoteOk m) (s : List Nat) (p : Nat) (named : Bool)
    (hp1 : p + 1 < s.length) (h92 : s.getD p 0 = 92)
    (hc : s.getD (p + 1) 0 = 123 ∨ s.getD (p + 1) 0 = 125) :
    scan m s p named = scan m s (p + 1) named := by
  have hd := drop_getD_cons s p (by scalar_tac)
  have hd1 := drop_getD_cons s (p + 1) hp1
  refine scan_advance m s p 1 named named ?_ (by scalar_tac) ?_
  · rw [hd, h92]
    simp only [List.take_succ_cons, List.take_zero]
    exact clean_ascii 92 (by decide)
  · rw [hd, hd1, h92, esc_brace_text m hq named _ _ hc]

theorem esc_named_scan (m : Middle) (hq : QuoteOk m) (hr : m.string.raw = false) (s : List Nat)
    (p : Nat) (named : Bool) (hp2 : p + 2 < s.length) (h92 : s.getD p 0 = 92)
    (h78 : s.getD (p + 1) 0 = 78) (h123 : s.getD (p + 2) 0 = 123) :
    scan m s p named = scan m s (p + 3) true := by
  have hd := drop_getD_cons s p (by scalar_tac)
  have hd1 : s.drop (p + 1) = s.getD (p + 1) 0 :: s.drop (p + 2) := drop_getD_cons s (p + 1) (by scalar_tac)
  have hd2 : s.drop (p + 2) = s.getD (p + 2) 0 :: s.drop (p + 3) := drop_getD_cons s (p + 2) hp2
  refine scan_advance m s p 3 named true ?_ (by scalar_tac) ?_
  · rw [hd, hd1, hd2, h92, h78, h123]
    simp only [List.take_succ_cons, List.take_zero]
    exact clean_cons 92 (by decide) _ (clean_cons 78 (by decide) _ (clean_ascii 123 (by decide)))
  · rw [hd, hd1, h92, h78, esc_named_text m hq hr named _ (by rw [getD_of_drop, Nat.add_zero, h123]),
      List.drop_drop]

theorem esc_cadv (m : Middle) (hq : QuoteOk m) (s : List Nat) (p : Nat) (named : Bool)
    (hp1 : p + 1 < s.length) (h92 : s.getD p 0 = 92)
    (h123 : s.getD (p + 1) 0 ≠ 123) (h125 : s.getD (p + 1) 0 ≠ 125)
    (hN : ¬(m.string.raw = false ∧ s.getD (p + 1) 0 = 78 ∧ s.getD (p + 2) 0 = 123)) :
    CAdv m s (p + 1) p named (cend false s (p + 1)) := by
  have hd : s.drop p = 92 :: s.drop (p + 1) := by rw [drop_getD_cons s p (by scalar_tac), h92]
  have hd1 : s.drop (p + 1) = s.getD (p + 1) 0 :: s.drop (p + 2) := drop_getD_cons s (p + 1) hp1
  have hv : (s.drop (p + 2)).getD 0 0 = s.getD (p + 2) 0 := by rw [getD_of_drop, Nat.add_zero]
  have hN' : ¬(m.string.raw = false ∧ s.getD (p + 1) 0 = 78 ∧ (s.drop (p + 2)).getD 0 0 = 123) := by
    rw [hv]
    exact hN
  have hstep : ∀ k, stringescapeseq.longest (92 :: s.getD (p + 1) 0 :: s.drop (p + 2)) = some k →
      text_from m named (s.drop p) = text_from m named (s.drop (p + k)) + k := by
    intro k hk
    rw [hd, hd1, esc_char_text m hq named _ _ k h123 h125 hN' hk, ← hd1, ← hd, List.drop_drop]
  have hc1 : Clean ((s.drop p).take 1) := by
    rw [hd, List.take_succ_cons, List.take_zero]
    exact clean_ascii 92 (by decide)
  unfold cend
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show p + 1 + 1 = p + 2 by scalar_tac, show p + 1 + 2 = p + 3 by scalar_tac]
  split
  · rename_i h
    obtain ⟨h13, h10⟩ := h
    have hp2 : p + 2 < s.length := lt_of_getD_ne s (p + 2) (by rw [h10]; decide)
    have hd2 : s.drop (p + 2) = s.getD (p + 2) 0 :: s.drop (p + 3) := drop_getD_cons s (p + 2) hp2
    simp only [CAdv]
    refine ⟨by scalar_tac, by scalar_tac, scan_advance m s p 3 named named ?_ (by scalar_tac)
      (hstep 3 (by rw [hd2, h13, h10]; exact esc_crlf _))⟩
    rw [hd, hd1, hd2, h13, h10]
    simp only [List.take_succ_cons, List.take_zero]
    exact clean_cons 92 (by decide) _ (clean_cons 13 (by decide) _ (clean_ascii 10 (by decide)))
  · rename_i h
    have h2 : stringescapeseq.longest (92 :: s.getD (p + 1) 0 :: s.drop (p + 2)) = some 2 :=
      esc_two _ _ (by rw [hv]; exact h)
    split
    · rename_i hlt
      simp only [CAdv]
      refine ⟨by scalar_tac, by scalar_tac, scan_advance m s p 2 named named ?_ (by scalar_tac)
        (hstep 2 h2)⟩
      rw [hd, hd1]
      simp only [List.take_succ_cons, List.take_zero]
      exact clean_cons 92 (by decide) _ (clean_ascii _ hlt)
    · rename_i hge
      have ht := hstep 2 h2
      split
      · rename_i hdec
        simp only [CAdv]
        unfold scan
        rw [ht, hd]
        have := outcome_shift m p (text_from m named (s.drop (p + 2)) + 1) [92] (s.drop (p + 1))
          (clean_ascii 92 (by decide))
        simp only [List.length_singleton, List.singleton_append] at this
        rw [this]
        exact outcome_bad m (p + 1) _ _ hdec (by rw [hd1]; exact List.cons_ne_nil _ _) (by scalar_tac)
      · rename_i ch n hdec
        obtain ⟨hn1, _, hn3⟩ := decode_width _ _ _ hdec
        rw [List.length_drop] at hn3
        have hall := decode_high _ ch n hdec (by rw [getD_of_drop, Nat.add_zero]; scalar_tac)
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by scalar_tac⟩
        have htk : (s.drop (p + 1)).take (n' + 1) = s.getD (p + 1) 0 :: (s.drop (p + 2)).take n' := by
          rw [hd1, List.take_succ_cons]
        have hrun := text_run m hq named s (p + 2) n' (by scalar_tac)
          (fun c hc => hall c (by rw [htk]; exact List.mem_cons_of_mem _ hc))
        simp only [CAdv]
        refine ⟨by scalar_tac, by scalar_tac, ?_⟩
        rw [show p + 1 + (n' + 1) = p + (n' + 2) by scalar_tac]
        refine scan_advance m s p (n' + 2) named named ?_ (by scalar_tac) ?_
        · rw [hd, List.take_succ_cons]
          exact clean_cons 92 (by decide) _ (clean_decode _ _ _ hdec)
        · rw [ht, hrun, show p + 2 + n' = p + (n' + 2) by scalar_tac]
          scalar_tac

theorem line_single_scan (m : Middle) (hq : QuoteOk m) (htr : m.string.quote.triple = false)
    (s : List Nat) (p : Nat) (named : Bool) (hp : p < s.length)
    (hl : s.getD p 0 = 10 ∨ s.getD p 0 = 13) :
    scan m s p named =
      .error (if m.in_field then .UnexpectedByte p else .UnexpectedByte m.string.opening) := by
  have hd := drop_getD_cons s p hp
  generalize hb : s.getD p 0 = b at hd hl
  have h92 : b ≠ 92 := by rcases hl with rfl | rfl <;> decide
  have h123 : b ≠ 123 := by rcases hl with rfl | rfl <;> decide
  have h125 : b ≠ 125 := by rcases hl with rfl | rfl <;> decide
  have hlb : line_end b = true := by rcases hl with rfl | rfl <;> rfl
  have he := ends_other m hq b (s.drop (p + 1)) (ne_quote m hq b (by rcases hl with rfl | rfl <;> decide)
    (by rcases hl with rfl | rfl <;> decide)) h123 h125
  have hn : FSTRING_MIDDLE m (b :: s.drop (p + 1)) = none := by
    simp [FSTRING_MIDDLE, middle_character, middle_escape, doubled_brace, middle_newline, named_escape,
      starts_esc_open, starts_esc_close, starts_esc_named, starts_open2, starts_close2, hlb, h92, h123,
      h125, esc_other b _ h92, htr]
  have ht : text_from m named (s.drop p) = 0 := by
    rw [hd]
    exact text_none m named _ (by simp [starts_close, h125]) he hn
  rw [scan_stop m s p named ht, hd]
  cases hf : m.in_field <;> simp [middle_refusal, he, starts_close, h125, hlb, hf]

theorem lone_close_scan (m : Middle) (hq : QuoteOk m) (hf : m.in_field = false) (s : List Nat)
    (p : Nat) (hp : p < s.length) (h125 : s.getD p 0 = 125) (h1 : s.getD (p + 1) 0 ≠ 125) :
    scan m s p false = .error (.UnexpectedByte p) := by
  have hd := drop_getD_cons s p hp
  rw [h125] at hd
  have hv : s[p + 1]?.getD 0 ≠ 125 := by rw [← List.getD_eq_getElem?_getD]; exact h1
  have he : ends_middle m (125 :: s.drop (p + 1)) = false := by
    simp [ends_middle, opens_field, closes_field, quote_head _ (quote_ne_zero m hq) 125 _
      (ne_quote m hq 125 (by decide) (by decide)), starts_open, starts_close, hf]
  have hn : FSTRING_MIDDLE m (125 :: s.drop (p + 1)) = none := by
    simp [FSTRING_MIDDLE, middle_character, middle_escape, doubled_brace, middle_newline, named_escape,
      starts_esc_open, starts_esc_close, starts_esc_named, starts_open2, starts_close2, is_close,
      esc_other 125 _ (by decide), newline_none 125 _ (by decide) (by decide), hv]
  have ht : text_from m false (s.drop p) = 0 := by
    rw [hd]
    exact text_none m false _ (by simp) he hn
  rw [scan_stop m s p false ht, hd]
  simp [middle_refusal, he, starts_close]

theorem open_doubled_scan (m : Middle) (hq : QuoteOk m) (hf : m.in_format_spec = false)
    (s : List Nat) (p : Nat) (named : Bool) (hp1 : p + 1 < s.length) (h0 : s.getD p 0 = 123)
    (h1 : s.getD (p + 1) 0 = 123) :
    scan m s p named = scan m s (p + 2) false := by
  have hd := drop_getD_cons s p (by scalar_tac)
  have hd1 : s.drop (p + 1) = s.getD (p + 1) 0 :: s.drop (p + 2) := drop_getD_cons s (p + 1) hp1
  refine scan_advance m s p 2 named false ?_ (by scalar_tac) ?_
  · rw [hd, hd1, h0, h1]
    simp only [List.take_succ_cons, List.take_zero]
    exact clean_cons 123 (by decide) _ (clean_ascii 123 (by decide))
  · rw [hd, h0, open_doubled_text m hq hf named _ (by rw [getD_of_drop, Nat.add_zero, h1]),
      List.drop_drop]

theorem close_doubled_scan (m : Middle) (hq : QuoteOk m) (hf : m.in_field = false)
    (s : List Nat) (p : Nat) (hp1 : p + 1 < s.length) (h0 : s.getD p 0 = 125)
    (h1 : s.getD (p + 1) 0 = 125) :
    scan m s p false = scan m s (p + 2) false := by
  have hd := drop_getD_cons s p (by scalar_tac)
  have hd1 : s.drop (p + 1) = s.getD (p + 1) 0 :: s.drop (p + 2) := drop_getD_cons s (p + 1) hp1
  refine scan_advance m s p 2 false false ?_ (by scalar_tac) ?_
  · rw [hd, hd1, h0, h1]
    simp only [List.take_succ_cons, List.take_zero]
    exact clean_cons 125 (by decide) _ (clean_ascii 125 (by decide))
  · rw [hd, h0, close_doubled_text m hq hf _ (by rw [getD_of_drop, Nat.add_zero, h1]), List.drop_drop]

theorem named_close_scan (m : Middle) (s : List Nat) (p : Nat) (hp : p < s.length)
    (h125 : s.getD p 0 = 125) : scan m s p true = scan m s (p + 1) false := by
  have hd := drop_getD_cons s p hp
  refine scan_advance m s p 1 true false ?_ (by scalar_tac) ?_
  · rw [hd, h125]
    simp only [List.take_succ_cons, List.take_zero]
    exact clean_ascii 125 (by decide)
  · rw [text_named m _ (by rw [starts_close, getD_of_drop, Nat.add_zero, h125]; rfl), List.drop_drop]

theorem stop_scan (m : Middle) (s : List Nat) (p : Nat) (named : Bool)
    (he : ends_middle m (s.drop p) = true) (hb : (named && starts "}" (s.drop p)) = false) :
    scan m s p named = .ok p := by
  rw [scan_stop m s p named (text_stop m named _ hb he)]
  simp [middle_refusal, he]

theorem end_scan (m : Middle) (hq : QuoteOk m) (s : List Nat) (p : Nat) (named : Bool)
    (hp : s.length ≤ p) : scan m s p named = .error (.UnexpectedByte m.string.opening) := by
  have hnil : s.drop p = [] := List.drop_eq_nil_of_le hp
  rw [scan_stop m s p named (by rw [hnil]; exact text_nil m named), hnil]
  have he : ends_middle m [] = false := by
    simp [ends_middle, opens_field, closes_field, quote_prefix _ (quote_ne_zero m hq), starts_open,
      starts_close, quote_ne_zero m hq]
  simp [middle_refusal, he, starts_close]

theorem refusal_none (m : Middle) (j : Nat) (w : List Nat) (h : middle_refusal m j w = none) :
    ends_middle m w = true := by
  unfold middle_refusal at h
  split at h
  · assumption
  · split at h
    · cases h
    · split at h <;> cases h

theorem middle_token_ok (m : Middle) (s : List Nat) (i : Nat) (t : Spec.Tok) (hi : i ≤ s.length)
    (he : ends_middle m (s.drop i) = false) (h : middle_token m s i = .ok t) :
    t.kind = middle_kind m.string ∧ t.start = i ∧ i < t.stop ∧ t.stop ≤ s.length := by
  unfold middle_token at h
  dsimp only at h
  generalize hn : middle_length m (s.drop i) = n at h
  cases hu : not_utf8 ((s.drop i).take n) <;>
    cases hr : middle_refusal m (i + n) ((s.drop i).drop n) <;> simp only [hu, hr] at h <;> cases h
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · have := refusal_none m _ _ hr
      rw [h0, List.drop_zero, he] at this
      cases this
    · scalar_tac
  · have hle := text_le m (s.drop i).length false (s.drop i)
    unfold middle_length at hn
    rw [hn, List.length_drop] at hle
    scalar_tac

end Proofs.Lexical.Middles
