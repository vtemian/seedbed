import Proofs.Lexical.StringBody
import Proofs.Lexical.SourceCharacter

namespace Proofs.Lexical.Strings

open Spec.Lexical Spec.Lexical.Re Proofs.Lexical.Re

def held (bytes : Bool) (read : List Nat) : Option Nat :=
  if bytes then not_ascii read else not_utf8 read

def res (bytes : Bool) (r : Re) (pos qa : Nat) (v : List Nat) : Except LexError Nat :=
  match held bytes (v.take (reach r v)) with
  | some k => .error (.UnexpectedByte (pos + k))
  | none =>
    match r.longest v with
    | some n => .ok (pos + n)
    | none => .error (.UnexpectedByte qa)

theorem err_eq {x y : Nat} (h : x = y) :
    (Except.error (LexError.UnexpectedByte x) : Except LexError Nat) = .error (.UnexpectedByte y) := by
  rw [h]

theorem ok_eq {x y : Nat} (h : x = y) : (Except.ok x : Except LexError Nat) = .ok y := by
  rw [h]

theorem not_utf8_decode (u : List Nat) (ch n : Nat) (h : decode u = some (ch, n)) :
    not_utf8 u = (not_utf8 (u.drop n)).map (· + n) := by
  obtain ⟨_, _, hn⟩ := decode_width u ch n h
  unfold not_utf8
  rw [characters_of_decode u ch n h]
  simp only [List.map_cons, List.sum_cons, List.length_drop]
  split_ifs <;> simp <;> scalar_tac

theorem held_cons (bytes : Bool) (c : Nat) (u : List Nat) (hc : c < 128) :
    held bytes (c :: u) = (held bytes u).map (· + 1) := by
  cases bytes
  · simp only [held, Bool.false_eq_true, ↓reduceIte]
    rw [not_utf8_decode (c :: u) c 1 (decode_ascii c u hc), List.drop_one, List.tail_cons]
  · simp [held, not_ascii, List.findIdx?_cons, Nat.not_le.2 hc]

theorem held_nil (bytes : Bool) : held bytes [] = none := by
  cases bytes <;> simp [held, not_ascii, not_utf8, characters, characters.go]

theorem held_bytes_high (c : Nat) (u : List Nat) (hc : 128 ≤ c) : held true (c :: u) = some 0 := by
  simp [held, not_ascii, List.findIdx?_cons, hc]

theorem decode_take_none (v : List Nat) (k : Nat) (h : decode v = none) : decode (v.take k) = none := by
  cases hd : decode (v.take k) with
  | none => rfl
  | some p =>
    obtain ⟨ch, n⟩ := p
    obtain ⟨hs, hp, hn⟩ := (decode_eq_some _ ch n).1 hd
    have := (decode_eq_some v ch n).2 ⟨hs, hp.trans (List.take_prefix k v), hn⟩
    rw [h] at this
    cases this

theorem held_text_bad (v : List Nat) (k : Nat) (h : decode v = none) (hk : 1 ≤ k) (hv : v ≠ []) :
    held false (v.take k) = some 0 := by
  simp only [held, Bool.false_eq_true, ↓reduceIte, not_utf8]
  rw [characters_of_decode_none _ (decode_take_none v k h)]
  have hl : 0 < (v.take k).length := by
    cases v with
    | nil => exact absurd rfl hv
    | cons a v =>
      cases k with
      | zero => cases hk
      | succ k => simp
  simp only [List.map_nil, List.sum_nil]
  simp only [hl, ↓reduceIte]

theorem reach_shift (r t : Re) (n : Nat) (v v' : List Nat)
    (hl : r.longest v = (t.longest v').map (· + n)) (hs : r.scanned v = t.scanned v' + n) :
    reach r v = reach t v' + n := by
  unfold reach
  rw [hl, hs]
  cases t.longest v' <;> rfl

theorem res_shift (bytes : Bool) (r t : Re) (pos qa n : Nat) (v v' : List Nat)
    (hl : r.longest v = (t.longest v').map (· + n)) (hs : r.scanned v = t.scanned v' + n)
    (hh : held bytes (v.take (reach t v' + n)) = (held bytes (v'.take (reach t v'))).map (· + n)) :
    res bytes r pos qa v = res bytes t (pos + n) qa v' := by
  unfold res
  rw [reach_shift r t n v v' hl hs, hh, hl]
  cases held bytes (v'.take (reach t v')) with
  | some k => exact err_eq (by scalar_tac)
  | none =>
    cases t.longest v' with
    | some m => exact ok_eq (by scalar_tac)
    | none => rfl

theorem res_step (bytes : Bool) (r t : Re) (c pos qa : Nat) (w : List Nat) (hc : c < 128)
    (h : r.longest (c :: w) = (t.longest w).map (· + 1) ∧ r.scanned (c :: w) = t.scanned w + 1) :
    res bytes r pos qa (c :: w) = res bytes t (pos + 1) qa w :=
  res_shift bytes r t pos qa 1 (c :: w) w h.1 h.2 (by rw [List.take_succ_cons, held_cons bytes c _ hc])

theorem res_congr (bytes : Bool) (a b : Re) (pos qa : Nat) (v : List Nat)
    (h : a.longest v = b.longest v ∧ a.scanned v = b.scanned v) :
    res bytes a pos qa v = res bytes b pos qa v := by
  simp only [res, reach, h.1, h.2]

theorem res_none (bytes : Bool) (r : Re) (pos qa : Nat) (v : List Nat)
    (h : r.longest v = none ∧ r.scanned v = 0) : res bytes r pos qa v = .error (.UnexpectedByte qa) := by
  simp only [res, reach, h.1, h.2, Option.getD_none, List.take_zero, held_nil]

theorem res_bad (bytes : Bool) (r : Re) (pos qa : Nat) (v : List Nat)
    (h : held bytes (v.take (reach r v)) = some 0) : res bytes r pos qa v = .error (.UnexpectedByte pos) := by
  simp only [res, h, Nat.add_zero]

theorem res_empty (bytes : Bool) (pos qa : Nat) (v : List Nat) : res bytes empty pos qa v = .ok pos := by
  simp only [res, reach, longest_empty, Option.getD_some, List.take_zero, held_nil, Nat.add_zero]

theorem quote_lt (q : Nat) (t : Re) (hB : Body q t) : q < 128 := by
  rcases hB.quote with h | h <;> rw [h] <;> decide

theorem high_plain (q : Nat) (t : Re) (hB : Body q t) (c : Nat) (hc : 128 ≤ c) :
    den (t.deriv c) = den t := by
  have := quote_lt q t hB
  exact hB.plain c (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)

theorem stay (q : Nat) (t : Re) (hB : Body q t) :
    ∀ (u w : List Nat), (∀ c ∈ u, 128 ≤ c) →
      t.longest (u ++ w) = (t.longest w).map (· + u.length) ∧
        t.scanned (u ++ w) = t.scanned w + u.length
  | [], w, _ => by simp
  | c :: u, w, hu => by
    have hc : 128 ≤ c := hu c List.mem_cons_self
    obtain ⟨h1, h2⟩ := stay q t hB u w (fun x hx => hu x (List.mem_cons_of_mem c hx))
    obtain ⟨g1, g2⟩ := step_cons t t c (u ++ w) (high_plain q t hB c hc) hB.not_nullable
      hB.classes hB.classes hB.live
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, g1, h1, List.length_cons]
      cases t.longest w <;> simp [Nat.add_assoc]
    · rw [List.cons_append, g2, h2, List.length_cons, Nat.add_assoc]

theorem utf8_high (c : Nat) (h : 128 ≤ c) : ∀ b ∈ utf8 c, 128 ≤ b := by
  intro b hb
  unfold utf8 at hb
  split_ifs at hb <;> simp at hb <;> scalar_tac

theorem take_app (u w : List Nat) (k : Nat) : (u ++ w).take (k + u.length) = u ++ w.take k := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.length_cons, ← Nat.add_assoc, List.cons_append, List.take_succ_cons, ih, List.cons_append]

theorem res_char (q : Nat) (r t : Re) (hB : Body q t) (pos qa : Nat) (v : List Nat) (ch n : Nat)
    (hd : decode v = some (ch, n)) (hhead : 128 ≤ v.headD 0)
    (hr : den (r.deriv (v.headD 0)) = den t) (hrn : r.nullable = false) (hrC : Classes r) :
    res false r pos qa v = res false t (pos + n) qa (v.drop n) := by
  obtain ⟨hs, ⟨rest, rfl⟩, rfl⟩ := (decode_eq_some v ch n).1 hd
  rw [List.drop_left]
  have hch : 128 ≤ ch := by
    rcases Nat.lt_or_ge ch 128 with h | h
    · have e : utf8 ch = [ch] := by simp only [utf8, h, ↓reduceIte]
      rw [e] at hhead
      simp only [List.cons_append, List.headD_cons] at hhead
      scalar_tac
    · exact h
  obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil (utf8_ne_nil ch)
  have hb : (utf8 ch ++ rest).headD 0 = b := by rw [hbs]; rfl
  rw [hb] at hr
  have hall := utf8_high ch hch
  have hstep := step_cons r t b (bs ++ rest) hr hrn hrC hB.classes hB.live
  have hstay := stay q t hB bs rest (fun x hx => hall x (by rw [hbs]; exact List.mem_cons_of_mem b hx))
  have hl : r.longest (utf8 ch ++ rest) = (t.longest rest).map (· + (utf8 ch).length) := by
    rw [hbs, List.cons_append, hstep.1, hstay.1, List.length_cons]
    cases t.longest rest <;> simp [Nat.add_assoc]
  have hsc : r.scanned (utf8 ch ++ rest) = t.scanned rest + (utf8 ch).length := by
    rw [hbs, List.cons_append, hstep.2, hstay.2, List.length_cons, Nat.add_assoc]
  apply res_shift false r t pos qa _ _ _ hl hsc
  rw [take_app]
  simp only [held, Bool.false_eq_true, ↓reduceIte]
  rw [not_utf8_decode _ ch _ ((decode_eq_some _ _ _).2 ⟨hs, List.prefix_append _ _, rfl⟩),
    List.drop_left]

theorem after_cr_congr (q : Nat) (t : Re) (hB : Body q t) (v : List Nat) (hv : v.headD 0 ≠ 10) :
    (after_cr t).longest v = t.longest v ∧ (after_cr t).scanned v = t.scanned v := by
  cases v with
  | nil =>
    rw [(nil_dead _ ((after_cr_nullable t).trans hB.not_nullable)).1,
      (nil_dead _ ((after_cr_nullable t).trans hB.not_nullable)).2,
      (nil_dead _ hB.not_nullable).1, (nil_dead _ hB.not_nullable).2]
    exact ⟨rfl, rfl⟩
  | cons c v =>
    exact cons_congr _ _ c v (after_cr_other t c hv) (after_cr_nullable t)
      (classes_after_cr t hB.classes) hB.classes

def cend (bytes : Bool) (s : List Nat) (p : Nat) : Except LexError Nat :=
  if s.getD p 0 = 13 ∧ s.getD (p + 1) 0 = 10 then .ok (p + 2)
  else if s.getD p 0 < 128 then .ok (p + 1)
  else if bytes then .error (.UnexpectedByte p)
  else match decode (s.drop p) with
    | none => .error (.UnexpectedByte p)
    | some (_, n) => .ok (p + n)

def skip (bytes : Bool) (s : List Nat) (p qa : Nat) : Except LexError Nat :=
  if s.getD p 0 = 92 then
    if s.length ≤ p + 1 then .error (.UnexpectedByte qa) else cend bytes s (p + 1)
  else cend bytes s p

def Adv (bytes : Bool) (t : Re) (s : List Nat) (lo qa : Nat) (goal : Except LexError Nat) :
    Except LexError Nat → Prop
  | .ok e => lo < e ∧ e ≤ s.length ∧ goal = res bytes t e qa (s.drop e)
  | .error x => .error x = goal

theorem drop_getD_cons (s : List Nat) (p : Nat) (h : p < s.length) :
    s.drop p = s.getD p 0 :: s.drop (p + 1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getD_eq_getElem?_getD, h]

theorem lt_of_getD_ne (s : List Nat) (i : Nat) (h : s.getD i 0 ≠ 0) : i < s.length := by
  by_contra hc
  apply h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)]

theorem headD_drop (s : List Nat) (i : Nat) : (s.drop i).headD 0 = s.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD]

theorem adv_mono (bytes : Bool) (t : Re) (s : List Nat) (lo qa : Nat) (g : Except LexError Nat)
    (x : Except LexError Nat) (h : Adv bytes t s (lo + 1) qa g x) : Adv bytes t s lo qa g x := by
  cases x with
  | ok e => exact ⟨by have := h.1; scalar_tac, h.2.1, h.2.2⟩
  | error x => exact h

theorem cend_adv (bytes : Bool) (q : Nat) (r t : Re) (hB : Body q t) (s : List Nat) (p qa : Nat)
    (hp : p < s.length) (hrC : Classes r) (hrn : r.nullable = false)
    (h13 : s.getD p 0 = 13 → den (r.deriv 13) = den (after_cr t))
    (hother : s.getD p 0 ≠ 13 → den (r.deriv (s.getD p 0)) = den t) :
    Adv bytes t s p qa (res bytes r p qa (s.drop p)) (cend bytes s p) := by
  have hd := drop_getD_cons s p hp
  have hA := classes_after_cr t hB.classes
  have hAn : (after_cr t).nullable = false := (after_cr_nullable t).trans hB.not_nullable
  unfold cend
  split_ifs with h1 h2 h3
  · have hp1 : p + 1 < s.length := lt_of_getD_ne s (p + 1) (by rw [h1.2]; decide)
    have hd1 := drop_getD_cons s (p + 1) hp1
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    rw [hd, hd1, h1.1, h1.2,
      res_step bytes r (after_cr t) 13 p qa _ (by decide)
        (step_cons r _ 13 _ (h13 h1.1) hrn hrC hA (after_cr_live t hB.live)),
      res_step bytes (after_cr t) t 10 (p + 1) qa _ (by decide)
        (step_cons _ t 10 _ (after_cr_lf t hB.lf) hAn hA hB.classes hB.live)]
  · refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    rw [hd]
    by_cases e13 : s.getD p 0 = 13
    · have n10 : (s.drop (p + 1)).headD 0 ≠ 10 := by
        rw [headD_drop]
        exact fun h => h1 ⟨e13, h⟩
      rw [e13, res_step bytes r (after_cr t) 13 p qa _ (by decide)
        (step_cons r _ 13 _ (h13 e13) hrn hrC hA (after_cr_live t hB.live))]
      exact res_congr _ _ _ _ _ _ (after_cr_congr q t hB _ n10)
    · exact res_step bytes r t _ p qa _ h2
        (step_cons r t _ _ (hother e13) hrn hrC hB.classes hB.live)
  · subst h3
    have n13 : s.getD p 0 ≠ 13 := by
      intro h
      rw [h] at h2
      exact h2 (by decide)
    have hst := step_cons r t _ (s.drop (p + 1)) (hother n13) hrn hrC hB.classes hB.live
    show Except.error _ = _
    apply Eq.symm
    apply res_bad
    rw [hd, reach_shift r t 1 _ _ hst.1 hst.2, List.take_succ_cons]
    exact held_bytes_high _ _ (Nat.le_of_not_lt h2)
  · have n13 : s.getD p 0 ≠ 13 := by
      intro h
      rw [h] at h2
      exact h2 (by decide)
    have hbool : bytes = false := by simpa using h3
    subst hbool
    have hst := step_cons r t _ (s.drop (p + 1)) (hother n13) hrn hrC hB.classes hB.live
    split
    · rename_i hdec
      show Except.error _ = _
      apply Eq.symm
      apply res_bad
      rw [reach_shift r t 1 _ _ (hd ▸ hst.1) (hd ▸ hst.2)]
      exact held_text_bad _ _ hdec (Nat.le_add_left 1 _) (by rw [hd]; exact List.cons_ne_nil _ _)
    · rename_i ch n hdec
      obtain ⟨hn1, _, hn3⟩ := decode_width _ _ _ hdec
      rw [List.length_drop] at hn3
      refine ⟨by scalar_tac, by scalar_tac, ?_⟩
      have hh : (s.drop p).headD 0 = s.getD p 0 := headD_drop s p
      rw [res_char q r t hB p qa (s.drop p) ch n hdec (by rw [hh]; exact Nat.le_of_not_lt h2)
        (by rw [hh]; exact hother n13) hrn hrC, List.drop_drop]

theorem skip_adv (bytes : Bool) (q : Nat) (t : Re) (hB : Body q t) (s : List Nat) (p qa : Nat)
    (hp : p < s.length) (hq : s.getD p 0 ≠ q)
    (h10 : s.getD p 0 = 10 → den (t.deriv 10) = den t)
    (h13 : s.getD p 0 = 13 → den (t.deriv 13) = den (after_cr t)) :
    Adv bytes t s p qa (res bytes t p qa (s.drop p)) (skip bytes s p qa) := by
  have hd := drop_getD_cons s p hp
  have hE := classes_escaped t hB.classes
  have hst : ∀ w, (t.longest (92 :: w) = ((escaped t).longest w).map (· + 1) ∧
      t.scanned (92 :: w) = (escaped t).scanned w + 1) := fun w =>
    step_cons t _ 92 w hB.backslash hB.not_nullable hB.classes hE (escaped_live t hB.live)
  unfold skip
  split_ifs with h92 hend
  · show Except.error _ = _
    have hnil : s.drop (p + 1) = [] := List.drop_eq_nil_of_le hend
    rw [hd, h92, hnil, res_step bytes t (escaped t) 92 p qa [] (by decide) (hst []),
      res_none bytes _ _ _ [] (nil_dead _ (escaped_nullable t))]
  · have hp1 : p + 1 < s.length := by scalar_tac
    have ha := cend_adv bytes q (escaped t) t hB s (p + 1) qa hp1 hE (escaped_nullable t)
      (fun _ => escaped_cr t) (fun h => escaped_other t _ h)
    have he : res bytes t p qa (s.drop p) = res bytes (escaped t) (p + 1) qa (s.drop (p + 1)) := by
      rw [hd, h92]
      exact res_step bytes t (escaped t) 92 p qa _ (by decide) (hst _)
    rw [he]
    exact adv_mono bytes t s p qa _ _ ha
  · refine cend_adv bytes q t t hB s p qa hp hB.classes hB.not_nullable h13 (fun n13 => ?_)
    by_cases e10 : s.getD p 0 = 10
    · rw [e10]
      exact h10 e10
    · exact hB.plain _ hq h92 e10 n13

end Proofs.Lexical.Strings
