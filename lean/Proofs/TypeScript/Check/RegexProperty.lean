import Proofs.TypeScript.Check.RegexWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex

open Spec.TypeScript
open view log context hex
open seedbed_typescript.check.regex.«name»

structure Gives (v : View) (s : Seen) (p : Regex.Read Bool) (found : Found) (after : Log) : Prop where
  value : found.value = p.value
  done : Done v s p.next p.issues found.next after

namespace property

structure Reads (v : View) (start : Nat) (key : Key) : Prop where
  next : key.next.val = (Regex.word v.spec start).next
  low : start ≤ key.next.val
  high : key.next.val ≤ v.spec.size
  pair : Word_ (v.spec.slice start key.next.val) key.word

theorem Reads.value {v : View} {start : Nat} {key : Key} (h : Reads v start key) :
    text (v.spec.slice start key.next.val) = (Regex.word v.spec start).value := by
  rw [h.next]
  rfl

theorem encode_short {l : List Nat} (h : l.length ≤ 21) : encode l = (pack l, 0) := by
  unfold encode
  rw [ite_eq_left (by scalar_tac), List.take_of_length_le h, List.drop_eq_nil_of_le h]
  rfl

theorem encode_long {l : List Nat} (h : l.length ≤ 42) :
    encode l = (pack (l.take 21), pack (l.drop 21)) := by
  unfold encode
  rw [ite_eq_left h, List.take_of_length_le (l := l.drop 21)
    (by rw [List.length_drop]; scalar_tac)]

theorem encode_near {l : List Nat} {c : Nat} (h : l.length < 21) :
    encode (l ++ [c]) = ((encode l).1 * 64 + digitOf c, (encode l).2) := by
  rw [encode_short (by rw [List.length_append, List.length_singleton]; scalar_tac),
    encode_short (Nat.le_of_lt h), pack_snoc]

theorem encode_middle {l : List Nat} {c : Nat} (h : 21 ≤ l.length) (g : l.length < 42) :
    encode (l ++ [c]) = ((encode l).1, (encode l).2 * 64 + digitOf c) := by
  rw [encode_long (by rw [List.length_append, List.length_singleton]; scalar_tac),
    encode_long (Nat.le_of_lt g), List.take_append_of_le_length h, List.drop_append_of_le_length h,
    pack_snoc]

theorem encode_far {l : List Nat} {c : Nat} (h : 42 ≤ l.length) :
    encode (l ++ [c]) = (0, (encode l).2) := by
  unfold encode
  rw [ite_eq_right (by simp; scalar_tac), List.drop_append_of_le_length (by scalar_tac),
    List.take_append_of_le_length (by simp; scalar_tac)]

theorem pack_small {l : List Nat} (h : ∀ c ∈ l, accepted c = true) (few : l.length ≤ 20) :
    pack l < 64 ^ 20 :=
  Nat.lt_of_lt_of_le (pack_lt l h) (Nat.pow_le_pow_right (by decide) few)

theorem read_word_loop_spec {v : View} (fits : v.Fits) (start : Usize) (fuel : Nat) :
    ∀ (head tail : U128) (pos : Usize), v.spec.size - pos.val ≤ fuel → start.val ≤ pos.val →
      pos.val ≤ v.spec.size → Word_ (v.spec.slice start.val pos.val) ⟨head, tail⟩ →
      read_word_loop v start head tail pos ⦃ r =>
        r.2.2.val = v.spec.skip accepted pos.val ∧ start.val ≤ r.2.2.val ∧
        r.2.2.val ≤ v.spec.size ∧ Word_ (v.spec.slice start.val r.2.2.val) ⟨r.1, r.2.1⟩ ⦄ := by
  have room := fits.size
  have size := v.spec_size
  induction fuel with
  | zero =>
    intro head tail pos left low high w
    have off : accepted (v.spec.code pos.val) = false := by
      rw [View.outside (by scalar_tac)]
      decide
    rw [read_word_loop.eq_def]
    step as ⟨c, hc⟩
    step with letter_spec as ⟨o, ho⟩
    rw [hc, off, ite_eq_right (by decide)] at ho
    rw [Option.map_eq_none_iff.mp ho, skip_stop v.spec off]
    exact (WP.spec_ok _).mpr ⟨rfl, low, high, w⟩
  | succ fuel ih =>
    intro head tail pos left low high w
    rw [read_word_loop.eq_def]
    step as ⟨c, hc⟩
    step with letter_spec as ⟨o, ho⟩
    cases ok_ : accepted (v.spec.code pos.val) with
    | false =>
      rw [hc, ok_, ite_eq_right (by decide)] at ho
      rw [Option.map_eq_none_iff.mp ho, skip_stop v.spec ok_]
      exact (WP.spec_ok _).mpr ⟨rfl, low, high, w⟩
    | true =>
      have inside : pos.val < v.spec.size := by
        by_contra far
        rw [View.outside (by scalar_tac)] at ok_
        exact absurd ok_ (by decide)
      rw [hc, ok_, ite_eq_left rfl] at ho
      obtain ⟨d, rfl, hd⟩ := Option.map_eq_some_iff.mp ho
      have wide := digit_bounds ok_
      rw [← hd] at wide
      have length := slice_length v.spec (i := start.val) (j := pos.val) high
      have known : ∀ e ∈ v.spec.slice start.val (pos.val + 1), accepted e = true := by
        rw [slice_snoc v.spec low inside]
        intro e he
        rcases List.mem_append.mp he with old | new
        · exact w.known e old
        · rw [List.mem_singleton.mp new]
          exact ok_
      have hh : head.val = (encode (v.spec.slice start.val pos.val)).1 := congrArg Prod.fst w.pair
      have ht : tail.val = (encode (v.spec.slice start.val pos.val)).2 := congrArg Prod.snd w.pair
      dsimp only
      have joined (count : Usize) (hcount : count.val = pos.val - start.val) : (
          if count < 21#usize then do
            let i1 ← head * 64#u128
            let i2 ← lift (core.convert.num.FromU128U32.from d)
            let head2 ← i1 + i2
            ok (head2, tail)
          else if count < 42#usize then do
            let i1 ← tail * 64#u128
            let i2 ← lift (core.convert.num.FromU128U32.from d)
            let tail2 ← i1 + i2
            ok (head, tail2)
          else ok (0#u128, tail) : Result (U128 × U128)) ⦃ r =>
            pairOf ⟨r.1, r.2⟩ = encode (v.spec.slice start.val (pos.val + 1)) ⦄ := by
        rw [slice_snoc v.spec low inside]
        have wide_ := core.convert.num.FromU128U32.from_val_eq d
        have big : (64 : Nat) ^ 20 * 64 = 85070591730234615865843651857942052864 := by decide
        by_cases near : count.val < 21
        · rw [ite_eq_left (show count < 21#usize by scalar_tac), encode_near (by scalar_tac), ← hh,
            ← ht, ← hd]
          have bound : head.val < 64 ^ 20 := by
            rw [hh]
            rw [encode_short (by scalar_tac)]
            exact pack_small w.known (by scalar_tac)
          step as ⟨i1, h1⟩
          simp only [lift, Std.bind_ok]
          step as ⟨sum, h3⟩
          simp [pairOf, h1, wide_, h3]
        rw [ite_eq_right (show ¬ count < 21#usize by scalar_tac)]
        by_cases middle : count.val < 42
        · rw [ite_eq_left (show count < 42#usize by scalar_tac),
            encode_middle (by scalar_tac) (by scalar_tac), ← hh, ← ht, ← hd]
          have bound : tail.val < 64 ^ 20 := by
            rw [ht]
            rw [encode_long (by scalar_tac)]
            exact pack_small (fun e he => w.known e (List.mem_of_mem_drop he))
              (by rw [List.length_drop]; scalar_tac)
          step as ⟨i1, h1⟩
          simp only [lift, Std.bind_ok]
          step as ⟨sum, h3⟩
          simp [pairOf, h1, wide_, h3]
        · rw [ite_eq_right (show ¬ count < 42#usize by scalar_tac), encode_far (by scalar_tac), ← ht]
          exact (WP.spec_ok _).mpr rfl
      step as ⟨count, hcount⟩
      step with joined count hcount as ⟨a, b, hw⟩
      step as ⟨next, hn⟩
      rw [← hn] at known hw
      rw [skip_step v.spec inside ok_, ← hn]
      exact ih a b next (by scalar_tac) (by scalar_tac) (by scalar_tac) ⟨known, hw⟩

@[step]
theorem read_word_spec {v : View} (fits : v.Fits) (start : Usize) (low : start.val ≤ v.spec.size) :
    read_word v start ⦃ r => Reads v start.val r ⦄ := by
  unfold read_word
  have first : Word_ (v.spec.slice start.val start.val) ⟨0#u128, 0#u128⟩ := by
    rw [slice_done v.spec (Nat.le_refl _)]
    exact ⟨by simp, by decide⟩
  step with read_word_loop_spec fits start _ 0#u128 0#u128 start (Nat.le_refl _) (Nat.le_refl _) low
    first as ⟨a, b, c, h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

theorem strings_spec {l : List Nat} {w : property_data.Word} (h : Word_ l w) :
    listed property_data.STRINGS.to_slice w ⦃ r =>
      r = Regex.PropertyData.strings.contains (text l) ⦄ :=
  listed_known strings_proper strings_table h

def loneAt (mode : Regex.Mode) (negated : Bool) (word : String) : Option Regex.Fault :=
  if Regex.PropertyData.strings.contains word = true then
    if (mode == .sets) = true then if negated = true then some .stringComplement else none
    else some .stringProperty
  else if Regex.PropertyData.categories.contains word = true then none
  else if Regex.PropertyData.binary.contains word = true then none
  else some .loneInvalid

theorem lone_fault_spec (mode : context.Mode) (negated : Bool) {l : List Nat} {w : property_data.Word}
    (h : Word_ l w) :
    lone_fault mode negated w ⦃ r => r.map Fault.spec = loneAt mode.spec negated (text l) ⦄ := by
  unfold lone_fault loneAt
  simp only [lift, Std.bind_ok]
  step with strings_spec h as ⟨a, ha⟩
  rw [← ha]
  cases a with
  | true =>
    simp only [↓reduceIte]
    step as ⟨b, hb⟩
    rw [← hb]
    cases b <;> cases negated <;> exact (WP.spec_ok _).mpr rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨b, hb⟩
    rw [← hb]
    cases b with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨d, hd⟩
      rw [← hd]
      cases d <;> exact (WP.spec_ok _).mpr rfl

theorem single_generates (mode : Regex.Mode) (negated : Bool) (start : Nat)
    (key : Regex.Read String) :
    Regex.singleProperty mode negated start key =
      if start = key.next then ⟨false, key.next, [⟨.loneMissing, start, key.next⟩]⟩
      else match loneAt mode negated key.value with
        | some fault => ⟨false, key.next, [⟨fault, start, key.next⟩]⟩
        | none => ⟨Regex.PropertyData.strings.contains key.value, key.next, []⟩ := by
  unfold Regex.singleProperty loneAt
  dsimp only
  by_cases empty : start = key.next
  · simp [empty]
  simp only [empty, beq_iff_eq, ↓reduceIte, bne_iff_ne, ne_eq, ite_not, Bool.or_eq_true]
  cases a : Regex.PropertyData.strings.contains key.value with
  | true => split_ifs <;> simp_all
  | false =>
    cases Regex.PropertyData.categories.contains key.value <;>
      cases Regex.PropertyData.binary.contains key.value <;> simp

theorem single_spec (ctx : Context) (negated : Bool) (start : Usize) {key : Key}
    (h : Reads ctx.input start.val key) {log : Log} {s : Seen} (t : Tracks log s) :
    single ctx negated start key log ⦃ r after =>
      let p := Regex.singleProperty ctx.spec.mode negated start.val (Regex.word ctx.input.spec start.val)
      r = p.value ∧ key.next.val = p.next ∧ Tracks after (s.note ctx.input.spec p.issues) ⦄ := by
  dsimp only
  rw [single_generates, ← h.next, ← h.value]
  unfold single
  by_cases empty : start.val = key.next.val
  · rw [ite_eq_left (UScalar.eq_of_val_eq empty), ite_eq_left empty]
    step with note_spec t as ⟨after, ha⟩
    exact ha
  rw [ite_eq_right (fun e => empty (congrArg _ e)), ite_eq_right empty]
  step with lone_fault_spec _ _ h.pair as ⟨o, ho⟩
  change _ = loneAt ctx.spec.mode _ _ at ho
  rw [← ho]
  cases o with
  | some fault =>
    simp only [Option.map_some]
    step with note_spec t as ⟨after, ha⟩
    exact ha
  | none =>
    simp only [lift, Std.bind_ok, Option.map_none]
    step with strings_spec h.pair as ⟨a, ha⟩
    exact ⟨ha, t⟩

def Property.spec : Property → Option String → Prop
  | .Category, o => o = some "General_Category"
  | .Script, o => ∃ x, o = some x ∧ x ≠ "General_Category"
  | .Unknown, o => o = none

theorem category_names : property_data.CATEGORY_NAMES.val.map pairOf =
    ["General_Category", "gc"].map (encode ∘ codes) := by
  decide +kernel

theorem script_names : property_data.SCRIPT_NAMES.val.map pairOf =
    ["Script", "sc", "Script_Extensions", "scx"].map (encode ∘ codes) := by
  decide +kernel

@[step]
theorem property_spec {l : List Nat} {w : property_data.Word} (h : Word_ l w) :
    property w ⦃ r => r.spec (Regex.PropertyData.names.lookup (text l)) ⦄ := by
  unfold property
  simp only [lift, Std.bind_ok]
  step with listed_known (by decide +kernel) category_names h as ⟨a, ha⟩
  cases a with
  | true =>
    have member := List.contains_iff_mem.mp ha.symm
    simp only [↓reduceIte, WP.spec_ok]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with e | e <;> rw [e]
    · exact (by decide : Regex.PropertyData.names.lookup "General_Category" = some "General_Category")
    · exact (by decide : Regex.PropertyData.names.lookup "gc" = some "General_Category")
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with listed_known (by decide +kernel) script_names h as ⟨b, hb⟩
    cases b with
    | true =>
      have member := List.contains_iff_mem.mp hb.symm
      simp only [↓reduceIte, WP.spec_ok]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with e | e | e | e <;> rw [e]
      · exact ⟨"Script", by decide, by decide⟩
      · exact ⟨"Script", by decide, by decide⟩
      · exact ⟨"Script_Extensions", by decide, by decide⟩
      · exact ⟨"Script_Extensions", by decide, by decide⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have off1 : text l ∉ ["General_Category", "gc"] := fun m => by
        rw [List.contains_iff_mem.mpr m] at ha
        contradiction
      have off2 : text l ∉ ["Script", "sc", "Script_Extensions", "scx"] := fun m => by
        rw [List.contains_iff_mem.mpr m] at hb
        contradiction
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at off1 off2
      change List.lookup _ _ = none
      simp [Regex.PropertyData.names, List.lookup, beq_eq_false_iff_ne.mpr off1.1,
        beq_eq_false_iff_ne.mpr off1.2, beq_eq_false_iff_ne.mpr off2.1,
        beq_eq_false_iff_ne.mpr off2.2.1, beq_eq_false_iff_ne.mpr off2.2.2.1,
        beq_eq_false_iff_ne.mpr off2.2.2.2]

theorem unknown_spec {kind : Property} {o : Option String} (h : kind.spec o) :
    unknown kind ⦃ r => r = o.isNone ⦄ := by
  cases kind with
  | Category => rw [show o = _ from h]; exact (WP.spec_ok _).mpr rfl
  | Script => obtain ⟨x, rfl, _⟩ := h; exact (WP.spec_ok _).mpr rfl
  | Unknown => rw [show o = _ from h]; exact (WP.spec_ok _).mpr rfl

theorem accepts_spec {kind : Property} {o : Option String} (h : kind.spec o) {l : List Nat}
    {w : property_data.Word} (g : Word_ l w) :
    accepts kind w ⦃ r => (!r) = (o.isSome && !(if o == some "General_Category" then
      Regex.PropertyData.categories else Regex.PropertyData.scripts).contains (text l)) ⦄ := by
  unfold accepts
  cases kind with
  | Category =>
    rw [show o = _ from h]
    apply WP.spec_mono (category_spec g)
    rintro r rfl
    simp
  | Script =>
    obtain ⟨x, rfl, off⟩ := h
    apply WP.spec_mono (script_spec g)
    rintro r rfl
    simp [off]
  | Unknown => rw [show o = _ from h]; exact (WP.spec_ok _).mpr rfl

theorem pair_spec {v : View} (fits : v.Fits) (start : Usize) {key : Key}
    (h : Reads v start.val key) (more : key.next.val < v.spec.size) {log : Log} {s : Seen}
    (t : Tracks log s) :
    pair v start key log ⦃ next after =>
      let p := Regex.propertyPair v.spec start.val (Regex.word v.spec start.val)
      p.value = false ∧ next.val ≤ v.spec.size ∧ Done v s p.next p.issues next after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold pair Regex.propertyPair
  dsimp only
  rw [← h.next, ← h.value]
  step with property_spec h.pair as ⟨kind, hk⟩
  generalize Regex.PropertyData.names.lookup (text (v.spec.slice start.val key.next.val)) = o at hk ⊢
  have keys : (if start = key.next then note log v Fault.NameMissing start start
      else do
        let b ← unknown kind
        if b = true then note log v Fault.NameInvalid start key.next else ok log) ⦃ after =>
      Tracks after (s.note v.spec (if start.val == key.next.val then
        [⟨.nameMissing, start.val, start.val⟩] else if o.isNone then
          [⟨.nameInvalid, start.val, key.next.val⟩] else [])) ⦄ := by
    by_cases empty : start.val = key.next.val
    · rw [ite_eq_left (UScalar.eq_of_val_eq empty)]
      rw [ite_eq_left (beq_iff_eq.mpr empty)]
      exact note_spec t _ _ _ _
    · rw [ite_eq_right (fun e => empty (congrArg _ e))]
      rw [ite_eq_right (fun e => empty (beq_iff_eq.mp e))]
      step with unknown_spec hk as ⟨b, hb⟩
      rw [← hb]
      cases b with
      | true => exact note_spec t _ _ _ _
      | false => exact (WP.spec_ok _).mpr t
  step with keys as ⟨log1, t1⟩
  step as ⟨first, hf⟩
  step with read_word_spec fits first (by scalar_tac) as ⟨value, hv⟩
  have at_ := hv.next
  rw [hf] at at_
  rw [← at_]
  have word_ := hv.value
  rw [hf] at word_
  rw [← word_]
  by_cases empty : value.next.val = first.val
  · rw [ite_eq_left (UScalar.eq_of_val_eq empty),
      ite_eq_left (beq_iff_eq.mpr (empty.trans hf))]
    step with note_spec t1 as ⟨after, ha⟩
    rw [← Seen.note_append, ← empty] at ha
    exact ⟨hv.high, rfl, ha⟩
  · rw [ite_eq_right (fun e => empty (congrArg _ e)),
      ite_eq_right (fun e => empty ((beq_iff_eq.mp e).trans hf.symm))]
    step with accepts_spec hk hv.pair as ⟨b, hb⟩
    rw [hf] at hb
    rw [← hb]
    cases b with
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.append_nil]
      exact (WP.spec_ok _).mpr ⟨hv.high, rfl, t1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      step with note_spec t1 as ⟨after, ha⟩
      rw [← Seen.note_append, hf] at ha
      exact ⟨hv.high, rfl, ha⟩

def bracedAt (ctx : Regex.Context) (pos : Nat) (negated : Bool) : Regex.Read Bool :=
  let v := ctx.input
  let key := Regex.word v (pos + 3)
  let p := if v.code key.next == 61 then Regex.propertyPair v (pos + 3) key
    else Regex.singleProperty ctx.mode negated (pos + 3) key
  let close := v.expectCode 125 p.next
  let legacy := if ctx.mode.wide then [] else [Regex.Issue.mk .propertyMode pos close.next]
  ⟨p.value, close.next, p.issues ++ close.issues ++ legacy⟩

theorem braced_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize) (negated : Bool)
    (inside : pos.val + 2 < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    braced ctx pos negated log ⦃ r after =>
      Gives ctx.input s (bracedAt ctx.spec pos.val negated) r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold braced bracedAt
  dsimp only
  rw [show ctx.spec.input = ctx.input.spec from rfl]
  step as ⟨start, hs⟩
  step with read_word_spec fits start (by scalar_tac) as ⟨key, hk⟩
  have hn := hk.next
  rw [hs] at hn
  step as ⟨c, hc⟩
  rw [hn] at hc
  rw [← hc]
  have finish_ {p : Regex.Read Bool} {stop : Usize} {value : Bool} {log1 : Log}
      (h1 : value = p.value) (h2 : stop.val = p.next)
      (t1 : Tracks log1 (s.note ctx.input.spec p.issues)) : (do
        let (next, log3) ← expect ctx.input 125#u32 stop log1
        let b ← wide ctx.mode
        if b then ok ({ value := value, next := next }, log3) else do
          let log4 ← note log3 ctx.input Fault.PropertyMode pos next
          ok ({ value := value, next := next }, log4) : Result (Found × Log)) ⦃ r after =>
        Gives ctx.input s ⟨p.value, (ctx.input.spec.expectCode 125 p.next).next, p.issues ++
          (ctx.input.spec.expectCode 125 p.next).issues ++ if ctx.spec.mode.wide = true then [] else
            [⟨.propertyMode, pos.val, (ctx.input.spec.expectCode 125 p.next).next⟩]⟩ r after ⦄ := by
    step with expect_spec fits 125#u32 (by decide) stop t1 as ⟨next, log3, e1, e2⟩
    rw [h2] at e1 e2
    rw [← Seen.note_append] at e2
    step as ⟨b, hb⟩
    have mode : ctx.spec.mode.wide = b := hb.symm
    rw [mode]
    cases b with
    | true =>
      simp only [↓reduceIte, List.append_nil]
      exact (WP.spec_ok _).mpr ⟨h1, e1, e2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step with note_spec e2 as ⟨after, ha⟩
      rw [← Seen.note_append, e1] at ha
      exact ⟨h1, e1, ha⟩
  by_cases equal : c = 61#u32
  · subst equal
    have more := code_at hc (by decide)
    simp only [↓reduceIte, Std.bind_ok]
    rw [ite_eq_left (show ((61#u32 : U32).val == 61) = true from rfl)]
    step with pair_spec fits start hk (by scalar_tac) t as ⟨r, h1, _, h2⟩
    obtain ⟨stop, log2⟩ := r
    rw [hs] at h1 h2
    have plain_ : (ok (log2, stop) : Result (Log × Usize)) ⦃ q => q = (log2, stop) ⦄ :=
      (WP.spec_ok _).mpr rfl
    apply WP.spec_bind plain_
    rintro _ rfl
    exact finish_ h1.symm h2.next h2.log
  · have off : (c.val == 61) = false :=
      beq_eq_false_iff_ne.mpr fun e => equal (UScalar.eq_of_val_eq e)
    simp only [equal, ↓reduceIte, off, Bool.false_eq_true]
    step with single_spec ctx negated start hk t as ⟨r, h1, h2, h3⟩
    obtain ⟨value, log1⟩ := r
    rw [hs] at h1 h2 h3
    have plain_ : (ok (log1, value) : Result (Log × Bool)) ⦃ q => q = (log1, value) ⦄ :=
      (WP.spec_ok _).mpr rfl
    apply WP.spec_bind plain_
    rintro _ rfl
    exact finish_ h1 h2 h3

theorem class_generates (ctx : Regex.Context) (pos : Nat) :
    Regex.classEscape ctx pos =
      let c := ctx.input.code (pos + 1)
      if c ∈ [100, 68, 115, 83, 119, 87] then some ⟨false, pos + 2, []⟩
      else if c = 112 ∨ c = 80 then
        if ctx.input.code (pos + 2) = 123 then some (bracedAt ctx pos (c == 80))
        else if ctx.mode.wide = true then
          some ⟨false, pos + 2, [⟨.propertyBraces, pos, pos + 2⟩]⟩
        else none
      else none := by
  unfold Regex.classEscape bracedAt
  dsimp only
  by_cases a : ctx.input.code (pos + 1) ∈ [100, 68, 115, 83, 119, 87]
  · rw [ite_eq_left a, ite_eq_left (List.contains_iff_mem.mpr a)]
    rfl
  rw [ite_eq_right a, ite_eq_right (fun h => a (List.contains_iff_mem.mp h))]
  by_cases b : ctx.input.code (pos + 1) = 112 ∨ ctx.input.code (pos + 1) = 80
  · rw [ite_eq_left b]
    have g : (ctx.input.code (pos + 1) == 112 || ctx.input.code (pos + 1) == 80) = true := by
      simpa using b
    by_cases d : ctx.input.code (pos + 2) = 123
    · simp [guard, g, d]
    · cases ctx.mode.wide <;> simp [guard, g, d]
  · rw [ite_eq_right b]
    have g : (ctx.input.code (pos + 1) == 112 || ctx.input.code (pos + 1) == 80) = false := by
      simpa using b
    simp [guard, g]

def Classed (v : View) (s : Seen) (log : Log) (p : Option (Regex.Read Bool)) (found : Option Found)
    (after : Log) : Prop :=
  match p, found with
  | none, none => after = log
  | some p, some found => Gives v s p found after
  | _, _ => False

theorem letter_known (c : U32) : (match c with
    | 68#uscalar => ok true | 83#uscalar => ok true | 87#uscalar => ok true
    | 100#uscalar => ok true | 115#uscalar => ok true | 119#uscalar => ok true
    | _ => ok false : Result Bool) ⦃ r => r = decide (c.val ∈ [100, 68, 115, 83, 119, 87]) ⦄ := by
  split
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  next a1 a2 a3 a4 a5 a6 =>
    rw [WP.spec_ok]
    symm
    rw [decide_eq_false_iff_not]
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e | e | e
    · exact a4 (UScalar.eq_of_val_eq e)
    · exact a1 (UScalar.eq_of_val_eq e)
    · exact a5 (UScalar.eq_of_val_eq e)
    · exact a2 (UScalar.eq_of_val_eq e)
    · exact a6 (UScalar.eq_of_val_eq e)
    · exact a3 (UScalar.eq_of_val_eq e)

theorem property_known (c : U32) : (match c with
    | 80#uscalar => ok true | 112#uscalar => ok true
    | _ => ok false : Result Bool) ⦃ r => r = decide (c.val = 112 ∨ c.val = 80) ⦄ := by
  split
  · exact (WP.spec_ok _).mpr (by decide)
  · exact (WP.spec_ok _).mpr (by decide)
  next a1 a2 =>
    rw [WP.spec_ok]
    symm
    rw [decide_eq_false_iff_not]
    rintro (e | e)
    · exact a2 (UScalar.eq_of_val_eq e)
    · exact a1 (UScalar.eq_of_val_eq e)

theorem class_escape_spec {ctx : Context} (fits : ctx.input.Fits) (pos : Usize)
    (inside : pos.val < ctx.input.spec.size) {log : Log} {s : Seen} (t : Tracks log s) :
    class_escape ctx pos log ⦃ r after =>
      Classed ctx.input s log (Regex.classEscape ctx.spec pos.val) r after ⦄ := by
  have room := fits.size
  have size := ctx.input.spec_size
  unfold class_escape
  rw [class_generates]
  step as ⟨c, hc⟩
  change c.val = ctx.spec.input.code _ at hc
  rw [← hc]
  apply WP.spec_bind (letter_known c)
  rintro a rfl
  by_cases plain_ : c.val ∈ [100, 68, 115, 83, 119, 87]
  · rw [ite_eq_left (decide_eq_true plain_), ite_eq_left plain_]
    step as ⟨n, hn⟩
    exact ⟨rfl, hn, t⟩
  rw [ite_eq_right (by simpa using plain_), ite_eq_right plain_]
  apply WP.spec_bind (property_known c)
  rintro a rfl
  by_cases letter_ : c.val = 112 ∨ c.val = 80
  case neg =>
    rw [ite_eq_right (by simpa using letter_), ite_eq_right letter_]
    exact (WP.spec_ok _).mpr rfl
  rw [ite_eq_left (decide_eq_true letter_), ite_eq_left letter_]
  step as ⟨d, hd⟩
  change d.val = ctx.spec.input.code _ at hd
  rw [← hd]
  by_cases brace : d = 123#u32
  · subst brace
    have more := code_at hd (by decide)
    rw [ite_eq_left rfl, ite_eq_left (show (123#u32 : U32).val = 123 from rfl)]
    have same : (decide (c = 80#u32)) = (c.val == 80) := by
      rw [Bool.eq_iff_iff]
      simp [UScalar.eq_equiv]
    rw [same]
    step with braced_spec fits pos _ (by scalar_tac) t as ⟨found, after, h⟩
    exact h
  rw [ite_eq_right brace, ite_eq_right (show ¬ d.val = 123 from fun e => brace (UScalar.eq_of_val_eq e))]
  step as ⟨w, hw⟩
  have mode : ctx.spec.mode.wide = w := hw.symm
  rw [mode]
  cases w with
  | true =>
    simp only [↓reduceIte]
    step as ⟨n, hn⟩
    step with note_spec t as ⟨after, h⟩
    rw [hn] at h
    exact ⟨rfl, hn, h⟩
  | false => exact (WP.spec_ok _).mpr rfl

end property

end seedbed_typescript.check.regex
