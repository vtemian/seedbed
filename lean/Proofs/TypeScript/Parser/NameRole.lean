import Proofs.TypeScript.Lexical.Token
import Spec.TypeScript.NameRole
open Aeneas Aeneas.Std Result

namespace seedbed_typescript

open Spec.TypeScript Spec.TypeScript.Initial

def specNameRole : name_role.NameRole → NameRole
  | .Ordinary => .ordinary
  | .Property => .property
  | .GenericType => .genericType

private abbrev Roles := Bool × Bool × Bool

open Lean in
private def table : List Roles := by
  run_tac
    let entries := tokenKinds.map fun k =>
      (NameRole.ordinary.accepts k, NameRole.property.accepts k, NameRole.genericType.accepts k)
    Elab.Tactic.closeMainGoal `table (toExpr entries)

private def entry (kind : TokenKind) : Roles :=
  table[kind.ctorIdx]?.getD (false, false, false)

private theorem entry_eq (k : TokenKind) : entry k =
    (NameRole.ordinary.accepts k, NameRole.property.accepts k, NameRole.genericType.accepts k) := by
  have h : tokenKinds.all (fun t => entry t ==
    (NameRole.ordinary.accepts t, NameRole.property.accepts t, NameRole.genericType.accepts t)) =
      true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (tokenKinds_complete k))

private def selectRole (r : NameRole) (e : Roles) : Bool :=
  match r with
  | .ordinary => e.1
  | .property => e.2.1
  | .genericType => e.2.2

private theorem accepts_eq (role : name_role.NameRole) (kind : token.TokenKind) :
    role.accepts kind = ok (selectRole (specNameRole role) (entry (specTokenKind kind))) := by
  cases role <;> cases kind <;> rfl

@[step]
theorem name_role.NameRole.accepts_spec (role : name_role.NameRole) (kind : token.TokenKind) :
    role.accepts kind ⦃ r => r = (specNameRole role).accepts (specTokenKind kind) ⦄ := by
  rw [accepts_eq, WP.spec_ok, entry_eq]
  cases role <;> rfl

end seedbed_typescript
