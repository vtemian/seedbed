import Spec.TypeScript.Full.ReadSpecifierRun
import Spec.TypeScript.Full.ReadValidity

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d stop : Nat} {tr : Derivation}
  {v : Specifier} {required typed aliased importing : Bool}

private theorem choice_hit {α : Type} {a b : Reply α} {x : α}
    (h : choiceReply a b = .hit x stop tr) : a = .hit x stop tr ∨ b = .hit x stop tr := by
  unfold choiceReply at h
  split at h
  · exact .inr h
  · exact .inl h

private theorem marked_hit {α : Type} {r : Rule} {label : String} {a : Reply α} {x : α}
    (h : markReply r label pos a = .hit x stop tr) : ∃ rest, a = .hit x stop rest := by
  cases a with
  | fail => cases h
  | hit _ _ rest => cases h; exact ⟨rest, rfl⟩

theorem moduleExportName_stop {t : Token} {n : Node}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (h : Read.run grammar src d .module_export_name ctx pos = .hit n stop tr) :
    t.span.stop = stop := by
  cases d with
  | zero => cases h
  | succ d =>
    rw [Read.run_module_export_name, Read.moduleExportNameReply] at h
    rcases choice_hit h with first | last
    · obtain ⟨_, key⟩ := marked_hit first
      cases d with
      | zero => cases key
      | succ d =>
        rw [Read.run_identifier_or_keyword, Read.identifierOrKeywordReply] at key
        rcases choice_hit key with property | hash
        · obtain ⟨_, name⟩ := marked_hit property
          cases d with
          | zero => cases name
          | succ d =>
            rw [Read.run_property_identifier, hs, nameReply] at name
            split at name <;> cases name <;> rfl
        · rw [hs, Leaf.read] at hash
          split at hash <;> cases hash <;> rfl
    · rw [hs, Leaf.read] at last
      split at last <;> cases last <;> rfl

private theorem name_stop {pair : Token × Node}
    (h : specifierNameReply src ctx pos d required = .hit pair stop tr) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
      t.span.stop = stop := by
  unfold specifierNameReply at h
  split at h
  · contradiction
  next t hs =>
    split at h
    · contradiction
    next =>
      cases hn : Read.run grammar src d .module_export_name ctx pos with
      | fail reason => cases required <;> cases reason <;> simp [hn, cutReply] at h
      | hit name last rest =>
        have he : last = stop := by
          cases required <;>
            simp only [hn, cutReply, Bool.false_eq_true, ↓reduceIte] at h <;> cases h <;> rfl
        exact ⟨t, hs, (moduleExportName_stop (src := src) (ctx := ctx) hs hn).trans he⟩

private theorem alias_bounds {t : Token} {pair : Node × Token × Node}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (h : aliasNamesReply src ctx pos d required = .hit pair stop tr) :
    t.span.stop ≤ stop ∧ stop ≤ src.length := by
  unfold aliasNamesReply at h
  split at h
  · contradiction
  next key p first hk =>
    split at h
    · contradiction
    next marker hm =>
      split at h
      · split at h
        · contradiction
        · split at h
          · contradiction
          next name last rest hn =>
            cases h
            obtain ⟨final, hf, rfl⟩ := name_stop hn
            rw [moduleExportName_stop (src := src) (ctx := ctx) hs hk]
            have b := (Read.scan_valid (src := src) hf).1.1.bounds
            exact ⟨Nat.le_trans (Read.scan_valid (src := src) hm).1.1.bounds.1 b.1, b.2⟩
      · contradiction

private theorem body_bounds {start : Nat}
    (h : partBodyReply src ctx pos d start typed aliased = .hit v stop tr) :
    v.start = start ∧ ∃ t,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
      t.span.stop ≤ stop ∧ stop ≤ src.length := by
  unfold partBodyReply at h
  split at h
  · split at h
    · contradiction
    next key token name last rest ha =>
      cases h
      unfold aliasChoiceReply at ha
      split at ha
      · contradiction
      next t hs => exact ⟨rfl, t, hs, alias_bounds (src := src) (ctx := ctx) hs ha⟩
  · split at h
    · contradiction
    next token name last rest hn =>
      cases h
      obtain ⟨t, hs, rfl⟩ := name_stop hn
      exact ⟨rfl, t, hs, Nat.le_refl _, (Read.scan_valid (src := src) hs).1.1.bounds.2⟩

private theorem part_bounds (h : partReply src ctx pos d typed aliased = .hit v stop tr) :
    v.start ≤ stop ∧ stop ≤ src.length := by
  unfold partReply at h
  split at h
  · contradiction
  next t hs =>
    have le : t.span.start ≤ t.span.stop := by
      have hv := (Read.scan_valid (src := src) hs).1.2.2
      split at hv
      · rw [hv]; exact Nat.le_refl _
      · exact Nat.le_of_lt hv
    split at h
    · split at h
      · cases hb : partBodyReply src ctx t.span.stop d t.span.start true aliased with
        | fail => rw [hb] at h; cases h
        | hit part last rest =>
          rw [hb] at h
          cases h
          obtain ⟨start, next, hn, lower, upper⟩ := body_bounds hb
          rw [start]
          exact ⟨Nat.le_trans le (Nat.le_trans (Read.scan_valid (src := src) hn).1.1.bounds.1 lower), upper⟩
      · contradiction
    · obtain ⟨start, next, hn, lower, upper⟩ := body_bounds h
      rw [hs] at hn
      cases hn
      rw [start]
      exact ⟨Nat.le_trans le lower, upper⟩

theorem specifierPartsReply_bounds
    (h : specifierPartsReply src ctx pos d importing = .hit v stop tr) :
    v.start ≤ stop ∧ stop ≤ src.length := by
  unfold specifierPartsReply specifierBranches at h
  rcases choice_hit h with a | more
  · obtain ⟨_, hit⟩ := marked_hit a
    exact part_bounds hit
  rcases choice_hit more with b | names
  · obtain ⟨_, hit⟩ := marked_hit b
    exact part_bounds hit
  rcases choice_hit names with c | e
  · obtain ⟨_, hit⟩ := marked_hit c
    exact part_bounds hit
  · obtain ⟨_, hit⟩ := marked_hit e
    exact part_bounds hit

end Spec.TypeScript.Full.Read
