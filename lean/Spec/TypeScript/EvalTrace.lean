import Spec.TypeScript.Segment
import Spec.TypeScript.Through

namespace Spec.TypeScript.Initial

def Safe {α : Type} (src : Source) (mode : Mode) (p : Nat) (r : Reply α) : Prop :=
  ∀ a q trace, r = .hit a q trace → Segment src mode p q trace.tokens

theorem gather_safe {α : Type} {src : Source} {mode : Mode} {f : Nat → Reply α}
    (hv : ∀ p, p ≤ src.length → Safe src mode p (f p)) (n p : Nat)
    (hp : p ≤ src.length) : Safe src mode p (gather f p n) := by
  induction n generalizing p with
  | zero => intro a q trace h; cases h
  | succ n ih =>
    intro a q trace h
    rw [gather] at h
    split at h
    · cases h; exact .empty hp
    · contradiction
    next v r xs he =>
      have hs := hv p hp v r xs he
      split at h
      · contradiction
      split at h
      · contradiction
      next vs t ys hr =>
        cases h
        exact hs.append (ih r hs.bounds.2 vs _ ys hr)

theorem Through.segment {α : Type} {src : Source} {mode : Mode} {step : Nat → Reply α}
    {done : α → Bool} {p q : Nat} {xs : List α} {tr : Derivation}
    (h : Through done step p xs q tr)
    (hv : ∀ i, i ≤ src.length → Safe src mode i (step i)) (hp : p ≤ src.length) :
    Segment src mode p q tr.tokens := by
  induction h with
  | stop hs _ _ => exact hv _ hp _ _ _ hs
  | next hs _ _ _ ih =>
    have first := hv _ hp _ _ _ hs
    exact first.append (ih first.bounds.2)

theorem eval_safe {Out} {src : Source} {call : Call Out}
    (hv : ∀ r (c : Context) p, p ≤ src.length → Safe src c.mode p (call r c p))
    {owner : Rule} {α : Type} (e : Form Out owner α) (c : Context) (p : Nat) (hp : p ≤ src.length) :
    Safe src c.mode p (eval src call c p e) := by
  induction e generalizing c p <;> intro a q trace h <;> rw [eval] at h
  case here | context | source => cases h; exact .empty hp
  case peek | numberAhead | stringAhead | malformedToken =>
    split at h <;> cases h
    exact .empty hp
  case tok | name =>
    split at h
    · contradiction
    next t hs =>
      split at h
      next hh =>
        try split at h; · contradiction
        cases h
        exact .one hs hh.2
      · contradiction
  case ref r => exact hv r c p hp a q trace h
  case within scope _ ih => exact ih (c.enter scope) p hp a q trace h
  case seq _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p hp v j xs he
      split at h
      · contradiction
      next w k ys hr =>
        cases h
        exact hs.append (ir c j hs.bounds.2 w _ ys hr)
  case scopedSeq scope _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p hp v j xs he
      split at h
      · contradiction
      next w k ys hr =>
        cases h
        exact hs.append (ir (c.enter (scope v)) j hs.bounds.2 w _ ys hr)
  case suffix _ _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p hp v j xs he
      split at h
      · split at h
        · cases h; exact hs
        · contradiction
        next w k ys hr =>
          cases h
          exact hs.append (ir c j hs.bounds.2 w _ ys hr)
      · cases h; exact hs
  case map _ _ ih =>
    split at h
    · contradiction
    next v j xs he => cases h; exact ih c p hp v _ _ he
  case tag _ _ ih =>
    split at h
    · split at h
      · contradiction
      next v j xs he => cases h; exact ih c p hp _ _ xs he
    · contradiction
  case guard _ _ ih | validate _ _ ih =>
    split at h
    · contradiction
    next v j xs he =>
      split at h
      · cases h; exact ih c p hp _ _ _ he
      · contradiction
  case choice _ _ il ir =>
    split at h
    · exact ir c p hp a q trace h
    · exact il c p hp a q trace h
  case look _ _ | observe _ _ =>
    split at h
    · contradiction
    · cases h; exact .empty hp
  case attempt _ ih =>
    split at h
    · contradiction
    · exact ih c p hp a q trace h
  case cut _ ih =>
    split at h
    · contradiction
    · exact ih c p hp a q trace h
  case many _ ih => exact gather_safe (ih c) _ _ hp a q trace h
  case through _ _ ih => exact (gatherThrough_hit_iff.mp h).2.segment (ih c) hp

theorem runFrom_safe {Out} (grammar : Grammar Out) (src : Source) (n : Nat) (entry : Option Nat)
    (r : Rule) (c : Context) (p : Nat) (hp : p ≤ src.length) :
    Safe src c.mode p (runFrom grammar src n entry r c p) := by
  induction n generalizing entry r c p with
  | zero => intro a q trace h; cases h
  | succ n ih =>
    simp only [runFrom]
    split
    · intro a q trace h; cases h
    · exact eval_safe (ih _) _ c p hp

theorem run_safe {Out} (grammar : Grammar Out) (src : Source) (n : Nat) (r : Rule)
    (c : Context) (p : Nat) (hp : p ≤ src.length) : Safe src c.mode p (run grammar src n r c p) :=
  runFrom_safe grammar src n none r c p hp

theorem runFile_replay {Out} {grammar : Grammar Out} {src : Source} {ctx : Context} {depth : Nat}
    {value : Out .file × Token} {next : Nat} {trace : Derivation}
    (h : runFile grammar src ctx depth = .hit value next trace) :
    next = src.length ∧ value.2.kind = .eof ∧
      replay src 0 (trace.tokens.map Token.goal) ctx.mode = some trace.tokens := by
  rw [runFile] at h
  split at h
  · contradiction
  · contradiction
  next v q xs hr =>
    have hs := run_safe grammar src depth .file ctx 0 (Nat.zero_le _) v q xs hr
    split at h
    · contradiction
    next t ht =>
      split at h
      next he =>
        have hh : t.span = ⟨src.length, src.length⟩ := by simpa [he] using (scan_valid ht).1.2.2
        cases h
        exact ⟨congrArg Span.stop hh, he, hs.finish ht he⟩
      · contradiction

theorem runFile_rebuild {Out} {grammar : Grammar Out} {src : Source} {ctx : Context} {depth : Nat}
    {value : Out .file × Token} {next : Nat} {trace : Derivation}
    (h : runFile grammar src ctx depth = .hit value next trace) :
    Spec.TypeScript.rebuild src trace.tokens = src :=
  replay_rebuild (runFile_replay h).2.2

end Spec.TypeScript.Initial
