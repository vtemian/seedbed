import Proofs.TypeScript.Parser.FullMeaning
import Proofs.TypeScript.Parser.Parse
import Spec.TypeScript.Full.CompleteNames
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

def Agrees (base : Nat) (s : Status) (b : Bool) : Prop :=
  match s with
  | .Present => b = true
  | .Missing => b = false
  | .Earlier => 0 < base

def Matches (base : Nat) (s : Summary) (v : Full.Node) : Prop :=
  Agrees base s.all v.completeNames ∧ Agrees base s.body v.parameterBody

def Valid (t : Table) (table : full.Table) : Prop :=
  ∀ i v, resolve table i = some v → ∃ s, t.get i = ok s ∧ Matches t.base.val s v

def combined (a b : Status) : Status :=
  match a with
  | .Present => b
  | .Missing => .Missing
  | .Earlier => .Earlier

theorem join_eq (a b : Status) : join a b = ok (combined a b) := by
  cases a <;> rfl

theorem plain_eq (s : Status) : plain s = ok ⟨s, s⟩ := rfl

theorem parameter_eq (mods body : Status) :
    parameter mods body = ok ⟨combined mods body, body⟩ := by
  rw [parameter, join_eq, Std.bind_ok]

theorem name_agrees (base : Nat) (start stop : Usize) :
    «name» start stop ⦃ r => Agrees base r (start.val != stop.val) ⦄ := by
  unfold «name»
  split
  · have eq : start.val = stop.val := by scalar_tac
    simp [Agrees, eq]
  · have ne : start.val ≠ stop.val := by scalar_tac
    simp [Agrees, ne]

variable {base : Nat} {s a b : Status} {x y : Bool} {v : Full.Node}

theorem Agrees.combine (ha : Agrees base a x) (hb : Agrees base b y) :
    Agrees base (combined a b) (x && y) := by
  cases a with
  | Present => change x = true at ha; rw [ha]; exact hb
  | Missing => change x = false at ha; rw [ha]; rfl
  | Earlier => exact ha

theorem Agrees.exact_zero (h : Agrees 0 s x) :
    (match s with | .Present => true | _ => false) = x := by
  cases s with
  | Present | Missing => exact Eq.symm h
  | Earlier => exact False.elim (Nat.not_lt_zero _ h)

theorem join_agrees (ha : Agrees base a x) (hb : Agrees base b y) :
    join a b ⦃ r => Agrees base r (x && y) ⦄ := by
  rw [join_eq, WP.spec_ok]
  exact ha.combine hb

theorem plain_agrees (h : Agrees base s v.completeNames)
    (same : v.parameterBody = v.completeNames) :
    plain s ⦃ r => Matches base r v ⦄ := by
  rw [plain_eq, WP.spec_ok]
  exact ⟨h, same.symm ▸ h⟩

theorem parameter_agrees (mods : Agrees base a x) (body : Agrees base b v.parameterBody)
    (all : v.completeNames = (x && v.parameterBody)) :
    parameter a b ⦃ r => Matches base r v ⦄ := by
  rw [parameter_eq, WP.spec_ok]
  exact ⟨by rw [all]; exact mods.combine body, body⟩

theorem join_total (a b : Status) : join a b ⦃ _ => True ⦄ := by
  simp [join_eq]

theorem plain_total (a : Status) : plain a ⦃ _ => True ⦄ := by
  simp [plain_eq]

theorem parameter_total (mods body : Status) : parameter mods body ⦃ _ => True ⦄ := by
  simp [parameter_eq]

theorem name_total (start stop : Usize) : «name» start stop ⦃ _ => True ⦄ :=
  WP.spec_mono (name_agrees 0 start stop) (fun _ _ => trivial)

end seedbed_typescript.parser.full.names
