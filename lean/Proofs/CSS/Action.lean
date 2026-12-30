import Proofs.CSS.Build
import Proofs.CSS.Classify
import Spec.CSS.Action

namespace Spec.CSS

theorem openGroup_kind {top k group} (h : openGroup top k = some group) :
    group ≠ .stylesheet := by
  cases k <;> simp [openGroup] at h <;> try subst group; simp
  split at h <;> cases h <;> simp

theorem classify_kind (src : Source) (ts : List Token) (ends : List Nat) (i : Nat) (nested : Bool) :
    classify src ts ends i nested ≠ .stylesheet := by
  have h := classify_cases src ts ends i nested
  intro eq
  simp [eq] at h

theorem openGroup_none {k : Kind} (h : closeFor k = none) (top : Branch) :
    openGroup top k = none := by
  cases k <;> first | rfl | contradiction

namespace Build

variable {s : Build} {size p : Nat} {t : Token}

theorem Ready.finishItem (h : Ready s size p) : Ready (s.finishItem p) size p := by
  unfold Build.finishItem
  split
  · exact h
  · exact h
  · exact (((h.endMark false).ready).endMark false).ready
  · exact (((h.endMark false).ready).endMark false).ready
  · exact (h.endMark false).ready

theorem Built.shift (h : Built s size p) (live : t.Advances size p) :
    Full (s.shift t) size t.stop := by
  unfold Build.shift
  split
  · exact h.leaf live
  next k hit =>
    rw [live.1]
    exact (h.beginMark (openGroup_kind hit)).leaf live

theorem Ready.perform (h : Ready s size p) (live : t.Advances size p)
    (src : Source) (ts : List Token) (ends : List Nat) (i : Nat) (a : Action) :
    Ready (s.perform src ts ends i t a) size t.stop := by
  have start := live.1
  subst p
  cases a with
  | shift => exact (h.toBuilt.shift live).ready
  | close | endAtRule => exact ((h.toBuilt.leaf live).ready.endMark false).ready
  | closeBlock =>
    have done := (h.finishItem.toBuilt.leaf live).ready
    exact ((done.endMark false).ready.endMark true).ready
  | separator => exact (h.finishItem.toBuilt.leaf live).ready
  | value => exact (h.toBuilt.leaf live).value (Nat.lt_of_le_of_lt (Nat.zero_le _) live.2.1)
  | priority =>
    rw [Build.perform]
    split
    · exact (((h.endMark false).toBuilt.beginMark (k := .important) (by decide)).leaf live).ready
    · exact (h.toBuilt.leaf live).ready
  | start =>
    exact ((h.toBuilt.beginMark (classify_kind src ts ends i (s.atDepth 0 == .block))).shift live).ready

theorem Ready.act (h : Ready s size p) (live : t.Advances size p)
    (src : Source) (ts : List Token) (ends : List Nat) (i : Nat) :
    Ready (s.act src ts ends i t) size t.stop :=
  h.perform live src ts ends i _

theorem act_close (matchEnd : componentClose (s.atDepth 0) = some t.kind)
    (src : Source) (ts : List Token) (ends : List Nat) (i : Nat) :
    s.act src ts ends i t = (s.leaf t).endMark t.stop false := by
  simp [act, action, matchEnd, perform]

theorem act_mismatch {close : Kind} (pending : componentClose (s.atDepth 0) = some close)
    (other : t.kind ≠ close) (plain : closeFor t.kind = none)
    (src : Source) (ts : List Token) (ends : List Nat) (i : Nat) :
    s.act src ts ends i t = s.leaf t := by
  simp [act, action, pending, other, perform, shift, openGroup_none plain]

theorem act_priority (src : Source) (ts : List Token) (ends : List Nat) (i : Nat)
    (value : s.atDepth 0 = .value) (delim : t.kind = .delim) (priority : important src ts i) :
    s.act src ts ends i t = ((s.endMark t.start false).beginMark .important t.start).leaf t := by
  simp [act, action, value, componentClose, delim, perform, priority]

@[simp]
theorem tokens_finishItem (s : Build) (stop : Nat) : (s.finishItem stop).tokens = s.tokens := by
  unfold finishItem
  split <;> simp

@[simp]
theorem tokens_shift (s : Build) (t : Token) : (s.shift t).tokens = s.tokens ++ [t] := by
  unfold shift
  split <;> simp

theorem tokens_act (s : Build) (src : Source) (ts : List Token) (ends : List Nat) (i : Nat)
    (t : Token) : (s.act src ts ends i t).tokens = s.tokens ++ [t] := by
  unfold act
  cases action (s.atDepth 0) (s.atDepth 1) t.kind <;> simp [perform]
  split <;> simp

@[simp]
theorem count_finishItem (s : Build) (stop : Nat) : (s.finishItem stop).count = s.count := by
  unfold finishItem
  split <;> simp

theorem count_shift (s : Build) (t : Token) : (s.shift t).count ≤ s.count + 2 := by
  unfold shift
  split <;> simp

theorem count_act (s : Build) (src : Source) (ts : List Token) (ends : List Nat) (i : Nat)
    (t : Token) : (s.act src ts ends i t).count ≤ s.count + 3 := by
  unfold act
  cases action (s.atDepth 0) (s.atDepth 1) t.kind <;> simp [perform]
  all_goals first
    | exact Nat.le_succ_of_le (count_shift _ _)
    | split <;> simp
    | simpa only [count_beginMark] using
        count_shift (s.beginMark (classify src ts ends i (s.atDepth 0 == .block)) t.start) t

end Build
end Spec.CSS
