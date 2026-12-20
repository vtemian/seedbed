import Spec.TypeScript.Lexical.PunctuatorLongest

namespace Spec.TypeScript

variable {src : Source} {pos stop : Nat} {mode : Mode} {kind : TokenKind} {goal : Goal}

theorem punctuator_spells (h : punctuator src pos mode = some (kind, stop)) :
    SpellsPunctuator src pos mode kind stop := by
  obtain ⟨first, hr, hf⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨before, e, after, he, hit, _⟩ := List.findSome?_eq_some_iff.mp hf
  exact spellsPunctuator_iff.mpr ⟨first, e, hr, by rw [he]; simp, hit⟩

theorem SpellsPunctuator.valid (h : SpellsPunctuator src pos mode kind stop) :
    kind ≠ .eof ∧ pos < stop ∧ stop ≤ src.length := by
  obtain ⟨bs, hm, he, _⟩ := h
  have ha : (kind, bs) ∈ punctuatorSpellings := List.mem_append_left _ hm
  obtain ⟨_, _, _, hn, hv⟩ := punctuatorSpellings_valid
  have hd : kind ≠ .eof := fun hk => hn (List.mem_map.mpr ⟨_, ha, hk⟩)
  have hl := List.all_eq_true.mp hv _ ha
  have hp : 0 < bs.length := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hl).1).1
  obtain ⟨hw, hb⟩ := matchBytes_bounds he
  exact ⟨hd, hw.symm ▸ Nat.lt_add_of_pos_right hp, hb (List.length_pos_iff.mp hp)⟩

theorem matchBytes_rebuild {bs : List Nat} (h : matchBytes src pos bs = some stop) :
    src.drop pos = bs ++ src.drop stop := by
  have hp := List.isPrefixOf_iff_prefix.mp ((matchBytes_suffix src pos bs).symm.trans
    (Option.isSome_iff_exists.mpr ⟨stop, h⟩))
  simpa only [List.drop_drop, (matchBytes_bounds h).1] using (List.prefix_iff_eq_append.mp hp).symm

private def validSplit (goal : Goal) (e : PunctuatorEntry) : Bool :=
  match splitPunctuator goal e.1 with
  | none => true
  | some short =>
    match e.2 with
    | [] => false
    | b :: rest => !rest.isEmpty && ordinaryPunctuators.contains (short, [b]) &&
        short != .lessSlash && short != .questionDot

private theorem validSplits (goal : Goal) :
    ordinaryPunctuators.all (validSplit goal) = true := by
  cases goal <;> decide +kernel

theorem contextualPunctuator_suffix (h : contextualPunctuator src pos goal mode = some (kind, stop)) :
    SpellsPunctuator src pos mode kind stop ∧
    ∃ full finish consumed rest, punctuator src pos mode = some (full, finish) ∧
      (full, consumed ++ rest) ∈ ordinaryPunctuators ∧ (kind, consumed) ∈ ordinaryPunctuators ∧
      src.drop pos = consumed ++ src.drop stop ∧ src.drop stop = rest ++ src.drop finish := by
  obtain ⟨⟨full, finish⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
  have hs := punctuator_spells hp
  obtain ⟨bs, hm, hb, _⟩ := hs
  unfold contextualHit at he
  split at he
  · cases he
    exact ⟨punctuator_spells hp, kind, stop, bs, [], hp, by simpa, hm, matchBytes_rebuild hb, rfl⟩
  next short hshort =>
    cases he
    have hv := List.all_eq_true.mp (validSplits goal) _ hm
    cases bs with
    | nil => simp [validSplit, hshort] at hv
    | cons b rest =>
      simp [validSplit, hshort] at hv
      obtain ⟨⟨⟨_, hc⟩, hl⟩, hq⟩ := hv
      rw [matchBytes] at hb
      obtain ⟨first, hr, ht⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      split at ht
      next hv =>
        change v = b at hv
        subst v
        refine ⟨⟨[b], hc, ?_, ?_⟩, full, finish, [b], rest, hp, hm, hc, byte_suffix hr,
          matchBytes_rebuild ht⟩
        · simp [matchBytes, hr]
        · simp [punctuatorGuard, hl, hq]
      · contradiction

theorem contextualPunctuator_none (src : Source) (pos : Nat) (goal : Goal) (mode : Mode) :
    contextualPunctuator src pos goal mode = none ↔
      ∀ kind stop, ¬ SpellsPunctuator src pos mode kind stop := by
  simp only [contextualPunctuator, Option.map_eq_none_iff, punctuator_none_iff]

end Spec.TypeScript
