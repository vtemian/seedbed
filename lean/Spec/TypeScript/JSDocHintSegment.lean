import Spec.TypeScript.Full.ReadRun
import Spec.TypeScript.EvalTrace

namespace Spec.TypeScript.Initial.Doc

def Stable (src : Source) (m : Mode) (t : Token) : Prop :=
  ∃ before raw, expandToken src m t = before ++ [raw] ∧ raw.span.stop = t.span.stop

theorem Stable.scan {src : Source} {m : Mode} {entry : Option Nat} {p : Nat} {goal : Goal}
    {t : Token} (h : Reader.scan ⟨m, entry⟩ src p goal = .ok t) : Stable src m t := by
  rw [Reader.scan] at h
  split at h
  · contradiction
  next packet read =>
    cases h
    refine ⟨packet.star.toList, packet.raw, ?_, (congrArg Span.stop packet.observable.2.1).symm⟩
    change expandToken src (Reader.mk m entry).mode packet.logical = packet.tokens
    exact expand_read read

inductive Logical (src : Source) (mode : Mode) : Nat → Nat → List Token → Prop where
  | empty {p} : Logical src mode p p []
  | cons {p t q ts} : Stable src mode t → Logical src mode t.span.stop q ts →
      Logical src mode p q (t :: ts)

namespace Logical

variable {src : Source} {mode : Mode} {p q r : Nat} {t : Token} {ts us : List Token}

theorem one {entry : Option Nat} {g : Goal}
    (hs : Reader.scan ⟨mode, entry⟩ src p g = .ok t) :
    Logical src mode p t.span.stop [t] := .cons (.scan hs) .empty

theorem append (h : Logical src mode p q ts) (k : Logical src mode q r us) :
    Logical src mode p r (ts ++ us) := by
  induction h with
  | empty => exact k
  | cons stable _ ih => exact .cons stable (ih k)

theorem nonempty (h : Logical src mode p q ts) (lt : p < q) : ts ≠ [] := by
  intro eq
  subst ts
  cases h
  exact Nat.lt_irrefl _ lt

theorem final_stop (h : Logical src mode p q (ts ++ [t])) : t.span.stop = q := by
  induction ts generalizing p with
  | nil => cases h with | cons _ rest => cases rest; rfl
  | cons _ _ ih => cases h with | cons _ rest => exact ih rest

theorem stable (h : Logical src mode p q ts) : ∀ x ∈ ts, Stable src mode x := by
  induction h with
  | empty => simp
  | cons first _ ih => simpa only [List.forall_mem_cons] using And.intro first ih

theorem of_segment (seg : Segment src mode p q ts) : Logical src mode p q ts := by
  induction seg with
  | empty => exact .empty
  | cons scan _ _ ih => exact .cons ⟨[], _, expand_plain scan, rfl⟩ ih

end Logical

def LogicalSafe {α : Type} (src : Source) (mode : Mode) (p : Nat) (r : Reply α) : Prop :=
  ∀ a q trace, r = .hit a q trace → Logical src mode p q trace.tokens

theorem logical_gather {α : Type} {src : Source} {mode : Mode} {f : Nat → Reply α}
    (hv : ∀ p, LogicalSafe src mode p (f p)) (n p : Nat) : LogicalSafe src mode p (gather f p n) := by
  induction n generalizing p with
  | zero => intro a q trace h; cases h
  | succ n ih =>
    intro a q trace h
    rw [gather] at h
    split at h
    · cases h; exact .empty
    · contradiction
    next v r xs he =>
      have hs := hv p v r xs he
      split at h
      · contradiction
      split at h
      · contradiction
      next vs t ys hr =>
        cases h
        exact hs.append (ih r vs _ ys hr)

theorem logical_through {α : Type} {src : Source} {mode : Mode} {step : Nat → Reply α}
    {done : α → Bool} {p q : Nat} {xs : List α} {tr : Derivation}
    (h : Through done step p xs q tr)
    (hv : ∀ i, LogicalSafe src mode i (step i)) :
    Logical src mode p q tr.tokens := by
  induction h with
  | stop hs _ _ => exact hv _ _ _ _ hs
  | next hs _ _ _ ih =>
    have first := hv _ _ _ _ hs
    exact first.append ih

theorem logical_eval {Out} {src : Source} {entry : Option Nat} {call : Call Out}
    (hv : ∀ r (c : Context) p, LogicalSafe src c.mode p (call r c p))
    {owner : Rule} {α : Type} (e : Form Out owner α) (c : Context) (p : Nat) :
    LogicalSafe src c.mode p (eval entry src call c p e) := by
  induction e generalizing c p <;> intro a q trace h <;> rw [eval] at h
  case here | context | source => cases h; exact .empty
  case peek | numberAhead | stringAhead | malformedToken =>
    split at h <;> cases h
    exact .empty
  case tok | name =>
    split at h
    · contradiction
    next t hs =>
      split at h
      ·
        try split at h; · contradiction
        cases h
        exact .one hs
      · contradiction
  case ref r => exact hv r c p a q trace h
  case within scope _ ih => exact ih (c.enter scope) p a q trace h
  case seq _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p v j xs he
      split at h
      · contradiction
      next w k ys hr =>
        cases h
        exact hs.append (ir c j w _ ys hr)
  case scopedSeq scope _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p v j xs he
      split at h
      · contradiction
      next w k ys hr =>
        cases h
        exact hs.append (ir (c.enter (scope v)) j w _ ys hr)
  case suffix _ _ _ il ir =>
    split at h
    · contradiction
    next v j xs he =>
      have hs := il c p v j xs he
      split at h
      · split at h
        · cases h; exact hs
        · contradiction
        next w k ys hr =>
          cases h
          exact hs.append (ir c j w _ ys hr)
      · cases h; exact hs
  case map _ _ ih =>
    split at h
    · contradiction
    next v j xs he => cases h; exact ih c p v _ _ he
  case tag _ _ ih =>
    split at h
    · split at h
      · contradiction
      next v j xs he => cases h; exact ih c p _ _ xs he
    · contradiction
  case guard _ _ ih | validate _ _ ih =>
    split at h
    · contradiction
    next v j xs he =>
      split at h
      · cases h; exact ih c p _ _ _ he
      · contradiction
  case choice _ _ il ir =>
    split at h
    · exact ir c p a q trace h
    · exact il c p a q trace h
  case look _ _ | observe _ _ =>
    split at h
    · contradiction
    · cases h; exact .empty
  case attempt _ ih =>
    split at h
    · contradiction
    · exact ih c p a q trace h
  case cut _ ih =>
    split at h
    · contradiction
    · exact ih c p a q trace h
  case many _ ih => exact logical_gather (ih c) _ _ a q trace h
  case through _ _ ih => exact logical_through (gatherThrough_hit_iff.mp h).2 (ih c)

theorem run_logical {Out} (g : Grammar Out) (src : Source) (d : Nat) (entry : Option Nat)
    (r : Rule) (c : Context) (p : Nat) : LogicalSafe src c.mode p (run g src d entry r c p) := by
  induction d generalizing entry r c p with
  | zero => intro a q tr h; cases h
  | succ d ih =>
    simp only [run]
    split
    · intro a q tr h; cases h
    · exact logical_eval (ih _) _ c p

end Spec.TypeScript.Initial.Doc

namespace Spec.TypeScript.Full.Read

open Initial

theorem run_logical {Out : Rule → Type} {g : Grammar Out} {src : Input} {d : Nat}
    {r : Rule} {ctx : Context} {p stop : Nat} {v : Out r} {tr : Derivation}
    (bound : p ≤ src.bytes.length) (hit : run g src d r ctx p = .hit v stop tr) :
    Doc.Logical src.bytes ctx.mode p stop tr.tokens := by
  rcases src with ⟨bytes, _ | entry, lang⟩
  · rw [run_plain] at hit
    exact .of_segment (Initial.run_safe (JavaScript.specialize lang g) bytes d r ctx p bound v stop tr hit)
  · rw [run_some] at hit
    exact Doc.run_logical (JavaScript.specialize lang g) bytes d (some entry) r ctx p v stop tr hit

end Spec.TypeScript.Full.Read
