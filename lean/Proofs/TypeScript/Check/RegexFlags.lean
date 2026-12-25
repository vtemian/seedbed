import Proofs.TypeScript.Check.RegexHex
import Proofs.TypeScript.Lexical.IdentifierClass
import Spec.TypeScript.Regex.Flags
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.flags

open Spec.TypeScript
open view log context hex

def mask : Nat → Nat
  | 100 => 1
  | 103 => 2
  | 105 => 4
  | 109 => 8
  | 115 => 16
  | 117 => 32
  | 118 => 64
  | 121 => 128
  | _ => 0

def summary (seen : List Nat) : Nat :=
  seen.foldr (fun c n => mask c ||| n) 0

def listed (n : Nat) (c : Nat) : Bool := n &&& mask c != 0

structure Holds (n : U8) (seen : List Nat) : Prop where
  known : ∀ c ∈ seen, c ∈ Regex.flagCodes
  bits : ∀ c ∈ Regex.flagCodes, (n.val &&& mask c != 0) = seen.contains c

theorem holds_nil : Holds 0#u8 [] := by
  refine ⟨by simp, ?_⟩
  decide

theorem mask_known (c : Nat) : mask c = 0 ↔ c ∉ Regex.flagCodes := by
  unfold mask Regex.flagCodes
  split <;> simp_all

@[step]
theorem bit_spec (c : U32) : bit c ⦃ r => r.val = mask c.val ⦄ := by
  by_cases known : c.val ∈ Regex.flagCodes
  · simp only [Regex.flagCodes, List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with h | h | h | h | h | h | h | h
    · rw [show c = 100#u32 from UScalar.eq_of_val_eq h]
      exact (WP.spec_ok _).mpr rfl
    · rw [show c = 103#u32 from UScalar.eq_of_val_eq h]
      exact (WP.spec_ok _).mpr rfl
    · rw [show c = 105#u32 from UScalar.eq_of_val_eq h]
      exact (WP.spec_ok _).mpr rfl
    · rw [show c = 109#u32 from UScalar.eq_of_val_eq h]
      exact (WP.spec_ok _).mpr rfl
    · rw [show c = 115#u32 from UScalar.eq_of_val_eq h]
      exact (WP.spec_ok _).mpr rfl
    · rw [show c = 117#u32 from UScalar.eq_of_val_eq h]
      exact (WP.spec_ok _).mpr rfl
    · rw [show c = 118#u32 from UScalar.eq_of_val_eq h]
      exact (WP.spec_ok _).mpr rfl
    · rw [show c = 121#u32 from UScalar.eq_of_val_eq h]
      exact (WP.spec_ok _).mpr rfl
  · rw [(mask_known c.val).mpr known]
    unfold bit
    split <;> first
      | exact (WP.spec_ok _).mpr rfl
      | exact absurd (by decide) known

theorem contains_eq (a b : U8) : contains a b = ok (a.val &&& b.val != 0) := by
  unfold contains
  simp only [lift, Std.bind_ok]
  congr 1

theorem fault_spec (inlined : Bool) {seen : U8} {codes : List Nat} (h : Holds seen codes)
    {flag : U8} {c : Nat} (hf : flag.val = mask c) :
    fault inlined seen flag ⦃ r => r.map Fault.spec = Regex.flagFault inlined codes c ⦄ := by
  unfold Regex.flagFault
  by_cases known : c ∈ Regex.flagCodes
  case neg =>
    have zero : flag = 0#u8 := by
      apply UScalar.eq_of_val_eq
      exact hf.trans ((mask_known c).mpr known)
    unfold fault
    simp [zero, known, Fault.spec]
  have at_ := h.bits c known
  have b117 := h.bits 117 (by decide)
  have b118 := h.bits 118 (by decide)
  rw [← hf] at at_
  change (seen.val &&& 32 != 0) = _ at b117
  change (seen.val &&& 64 != 0) = _ at b118
  have present : Regex.flagCodes.contains c = true := by simpa using known
  simp only [present, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← at_, ← b117, ← b118]
  unfold fault
  simp only [contains_eq, Std.bind_ok]
  change _ ⦃ _ ⦄
  generalize (seen.val &&& flag.val != 0) = again
  have m32 : (32#u8).val = 32 := rfl
  have m64 : (64#u8).val = 64 := rfl
  rw [m32, m64]
  generalize (seen.val &&& 32 != 0) = wide
  generalize (seen.val &&& 64 != 0) = sets
  simp only [Regex.flagCodes, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show flag = 1#u8 from UScalar.eq_of_val_eq hf]
    cases again <;> cases inlined <;> cases wide <;> cases sets <;> exact (WP.spec_ok _).mpr rfl
  · rw [show flag = 2#u8 from UScalar.eq_of_val_eq hf]
    cases again <;> cases inlined <;> cases wide <;> cases sets <;> exact (WP.spec_ok _).mpr rfl
  · rw [show flag = 4#u8 from UScalar.eq_of_val_eq hf]
    cases again <;> cases inlined <;> cases wide <;> cases sets <;> exact (WP.spec_ok _).mpr rfl
  · rw [show flag = 8#u8 from UScalar.eq_of_val_eq hf]
    cases again <;> cases inlined <;> cases wide <;> cases sets <;> exact (WP.spec_ok _).mpr rfl
  · rw [show flag = 16#u8 from UScalar.eq_of_val_eq hf]
    cases again <;> cases inlined <;> cases wide <;> cases sets <;> exact (WP.spec_ok _).mpr rfl
  · rw [show flag = 32#u8 from UScalar.eq_of_val_eq hf]
    cases again <;> cases inlined <;> cases wide <;> cases sets <;> exact (WP.spec_ok _).mpr rfl
  · rw [show flag = 64#u8 from UScalar.eq_of_val_eq hf]
    cases again <;> cases inlined <;> cases wide <;> cases sets <;> exact (WP.spec_ok _).mpr rfl
  · rw [show flag = 128#u8 from UScalar.eq_of_val_eq hf]
    cases again <;> cases inlined <;> cases wide <;> cases sets <;> exact (WP.spec_ok _).mpr rfl

theorem distinct_masks : ∀ c ∈ Regex.flagCodes, ∀ d ∈ Regex.flagCodes,
    (mask c &&& mask d != 0) = (d == c) := by
  decide

theorem Holds.add {seen next : U8} {codes : List Nat} (h : Holds seen codes) {c : Nat}
    (known : c ∈ Regex.flagCodes) (joined : next.val = seen.val ||| mask c) :
    Holds next (c :: codes) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · rcases List.mem_cons.mp hd with rfl | old
    · exact known
    · exact h.known d old
  · rw [joined, Nat.and_or_distrib_right, List.contains_cons, ← h.bits d hd,
      ← distinct_masks c known d hd]
    generalize mask c &&& mask d = a
    generalize seen.val &&& mask d = b
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, Nat.or_eq_zero_iff, Bool.or_eq_true]
    by_cases a = 0 <;> by_cases b = 0 <;> simp_all

@[step]
theorem flag_at_spec {v : View} (fits : v.Fits) (pos : Usize) (low : pos.val ≤ v.spec.size) :
    flag_at v pos ⦃ r => r.map (fun p => (p.1.val, p.2.val)) =
      if pos.val < v.spec.size ∧ identifierPartCode (v.spec.point pos.val) = true then
        some (mask (v.spec.point pos.val), pos.val + v.spec.width pos.val) else none ⦄ := by
  unfold flag_at
  step as ⟨n, hn⟩
  by_cases done : pos ≥ n
  · rw [ite_eq_left done, ite_eq_right (fun h => by scalar_tac), WP.spec_ok]
    rfl
  rw [ite_eq_right done]
  step as ⟨found, hv, hp⟩
  step with scanner.identifier.is_identifier_part_spec as ⟨part, h⟩
  rw [hv] at h
  rw [← h]
  cases part with
  | false => simp
  | true =>
    simp only [↓reduceIte, and_true]
    step as ⟨b, hb⟩
    rw [ite_eq_left (by scalar_tac)]
    simp [hb, hv, hp]

theorem scan_loop_spec {v : View} (fits : v.Fits) (inlined : Bool) (fuel : Nat) :
    ∀ (pos : Usize) (seen : U8) (codes : List Nat) (log : Log) (s : Seen),
      v.spec.size - pos.val ≤ fuel → pos.val ≤ v.spec.size → Holds seen codes → Tracks log s →
      scan_loop pos v inlined log seen ⦃ r =>
        Holds r.2.1 (Regex.scanFlags v.spec inlined codes pos.val).value ∧
        r.2.2.val = (Regex.scanFlags v.spec inlined codes pos.val).next ∧
        r.2.2.val ≤ v.spec.size ∧
        Tracks r.1 (s.note v.spec (Regex.scanFlags v.spec inlined codes pos.val).issues) ⦄ := by
  induction fuel with
  | zero =>
    intro pos seen codes log s left low held t
    have done : ¬ pos.val < v.spec.size := by scalar_tac
    rw [scan_loop.eq_def, Regex.scanFlags.eq_def]
    step as ⟨o, ho⟩
    rw [ite_eq_right (fun h => done h.1)] at ho
    rw [Option.map_eq_none_iff.mp ho, dite_eq_right done]
    exact (WP.spec_ok _).mpr ⟨held, rfl, low, t⟩
  | succ fuel ih =>
    intro pos seen codes log s left low held t
    rw [scan_loop.eq_def, Regex.scanFlags.eq_def]
    step as ⟨o, ho⟩
    by_cases more : pos.val < v.spec.size
    case neg =>
      rw [ite_eq_right (fun h => more h.1)] at ho
      rw [Option.map_eq_none_iff.mp ho, dite_eq_right more]
      exact (WP.spec_ok _).mpr ⟨held, rfl, low, t⟩
    rw [dite_eq_left more]
    by_cases part : identifierPartCode (v.spec.point pos.val) = true
    case neg =>
      rw [ite_eq_right (fun h => part h.2)] at ho
      rw [Option.map_eq_none_iff.mp ho, ite_eq_left (by simpa using part)]
      exact (WP.spec_ok _).mpr ⟨held, rfl, low, t⟩
    rw [ite_eq_left ⟨more, part⟩] at ho
    rw [ite_eq_right (by simpa using part)]
    obtain ⟨⟨flag, next⟩, rfl, eq⟩ := Option.map_eq_some_iff.mp ho
    obtain ⟨hf, hn⟩ := Prod.mk.inj eq
    dsimp only at hf hn ⊢
    have wide := (fits.width_at pos.val).1
    have whole := fits.whole pos.val more
    rw [Nat.max_eq_right wide, ← hn]
    step with fault_spec inlined held hf as ⟨o1, h1⟩
    rw [← h1]
    cases o1 with
    | none =>
      have known : v.spec.point pos.val ∈ Regex.flagCodes := by
        by_contra other
        simp [Regex.flagFault, other] at h1
      simp only [Option.map_none, lift, Std.bind_ok]
      exact ih next _ _ log s (by scalar_tac) (by scalar_tac)
        (held.add known (by rw [UScalar.val_or, hf])) t
    | some fault =>
      simp only [Option.map_some]
      step with note_spec t as ⟨after, ha⟩
      rw [Seen.note_cons]
      exact ih next seen codes after _ (by scalar_tac) (by scalar_tac) held ha

theorem scan_spec {v : View} (fits : v.Fits) (inlined : Bool) (start : Flags)
    (low : start.next.val ≤ v.spec.size) {codes : List Nat} (held : Holds start.seen codes)
    {log : Log} {s : Seen} (t : Tracks log s) :
    scan v inlined start log ⦃ r after =>
      Holds r.seen (Regex.scanFlags v.spec inlined codes start.next.val).value ∧
      r.next.val = (Regex.scanFlags v.spec inlined codes start.next.val).next ∧
      r.next.val ≤ v.spec.size ∧
      Tracks after (s.note v.spec (Regex.scanFlags v.spec inlined codes start.next.val).issues) ⦄ := by
  unfold scan
  step with scan_loop_spec fits inlined _ start.next start.seen codes log s (Nat.le_refl _) low held t
    as ⟨a, b, c, h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

theorem read_flags_spec {v : View} (fits : v.Fits) {log : Log} {s : Seen} (t : Tracks log s) :
    read_flags v log ⦃ r after => r.spec = (Regex.readFlags v.spec).value ∧
      Tracks after (s.note v.spec (Regex.readFlags v.spec).issues) ⦄ := by
  unfold read_flags Regex.readFlags
  dsimp only
  step with scan_spec fits false ⟨0#u8, 0#usize⟩ (Nat.zero_le _) holds_nil t as
    ⟨r, after, held, _, _, h⟩
  change Tracks after (s.note v.spec (Regex.scanFlags v.spec false [] 0).issues) at h
  change Holds r.seen (Regex.scanFlags v.spec false [] 0).value at held
  have a := held.bits 117 (by decide)
  have b := held.bits 118 (by decide)
  change (r.seen.val &&& (32#u8).val != 0) = _ at a
  change (r.seen.val &&& (64#u8).val != 0) = _ at b
  simp only [contains_eq, Std.bind_ok]
  rw [← a, ← b]
  cases (r.seen.val &&& (32#u8).val != 0) <;> cases (r.seen.val &&& (64#u8).val != 0) <;>
    exact (WP.spec_ok _).mpr ⟨rfl, h⟩

@[step]
theorem modifiers_spec {v : View} (fits : v.Fits) (pos : Usize) (low : pos.val ≤ v.spec.size)
    {log : Log} {s : Seen} (t : Tracks log s) :
    modifiers v pos log ⦃ next after =>
      Done v s (Regex.modifiers v.spec pos.val).next (Regex.modifiers v.spec pos.val).issues
        next after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold modifiers Regex.modifiers
  dsimp only
  step with scan_spec fits true ⟨0#u8, pos⟩ low holds_nil t as ⟨set, log1, held, hn, hl, t1⟩
  step as ⟨c, hc⟩
  rw [hn] at hc
  rw [← hc]
  by_cases dash : c = 45#u32
  case neg =>
    have other : (c.val == 45) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun h => dash (UScalar.eq_of_val_eq h)
    rw [other, ite_eq_left (bne_iff_ne.mpr dash)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hn]
    step with expect_spec fits 58#u32 (by decide) set.next t1 as ⟨next, after, h1, h2⟩
    rw [hn, ← Seen.note_append] at h2
    rw [hn] at h1 ⊢
    exact ⟨h1, h2⟩
  subst dash
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [← hn] at hc
  have inside := code_at hc (by decide)
  step as ⟨second, hs⟩
  rw [hn] at hs
  step with scan_spec fits true { set with next := second } (by dsimp only; scalar_tac) held t1 as
    ⟨clear, log2, _, hm, _, t2⟩
  rw [hs, ← Seen.note_append] at t2
  rw [hs] at hm
  step as ⟨first, hf⟩
  rw [← hm, ← hf]
  have noted : (if clear.next = first then note log2 v Fault.EmptyModifiers pos clear.next
      else ok log2) ⦃ r => Tracks r (s.note v.spec ((Regex.scanFlags v.spec true [] pos.val).issues ++
        (Regex.scanFlags v.spec true (Regex.scanFlags v.spec true [] pos.val).value
          ((Regex.scanFlags v.spec true [] pos.val).next + 1)).issues ++
        if clear.next.val == first.val then [⟨.emptyModifiers, pos.val, clear.next.val⟩] else [])) ⦄ := by
    rw [Seen.note_append]
    by_cases same : clear.next = first
    · subst same
      simp only [↓reduceIte, beq_self_eq_true]
      exact note_spec t2 _ _ _ _
    · have other : (clear.next.val == first.val) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun h => same (UScalar.eq_of_val_eq h)
      simp only [same, other, Bool.false_eq_true, ↓reduceIte]
      simpa using t2
  step with noted as ⟨log3, t3⟩
  step with expect_spec fits 58#u32 (by decide) clear.next t3 as ⟨next, after, h1, h2⟩
  rw [← Seen.note_append] at h2
  exact ⟨h1, h2⟩

end seedbed_typescript.check.regex.flags
