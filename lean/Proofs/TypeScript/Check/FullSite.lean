import Proofs.TypeScript.Parser.FullRoleSearch
import Proofs.TypeScript.Parser.FullCheckEdges
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.site

open Spec.TypeScript
open parser.full check_stack check_view source_file

theorem role_eq {r : Role} {key : String} (hr : RoleRel r key)
    (i : Usize) (label : String) (known : Full.CheckView.roleKey i.val = some label) :
    role r i = ok (key == label) := by
  rw [role]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro eq
    exact Option.some.inj (hr.symm.trans ((congrArg Full.CheckView.roleKey
      (congrArg UScalar.val eq)).trans known))
  · intro eq
    subst label
    have same := Full.CheckView.role_injective hr known
    change (r : Usize) = i
    scalar_tac

private theorem token_value {src : Source} {x : SourceFile} {v : Value} {k : TokenKind}
    (val : DataRel src x v (.token (some k))) :
    ∃ word, v = .Token (some word) ∧ specTokenKind word = k := by
  generalize eq : Full.CheckView.Payload.token (some k) = payload at val
  cases val with
  | token word =>
    cases word with
    | none => cases Full.CheckView.Payload.token.inj eq
    | some w =>
      have key := Full.CheckView.Payload.token.inj eq
      exact ⟨w, rfl, (Option.some.inj key).symm⟩
  | _ => contradiction

theorem token_spec {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src x) (here : At src x h n) {role : String} {k : TokenKind}
    (pos : (Full.CheckView.fields n)[0]? = some ⟨role, .token (some k)⟩) :
    token x h ⦃ r => ∃ t, r = some t ∧ specTokenKind t = k ⦄ := by
  rw [token]
  apply WP.spec_bind (all.fields here 0#usize)
  intro got found
  change Read src x got (Full.CheckView.fields n)[0]? at found
  rw [pos] at found
  cases found with
  | cell _ val =>
    obtain ⟨word, key, eq⟩ := token_value val
    simp only [key]
    exact (WP.spec_ok _).mpr ⟨word, rfl, eq⟩

end seedbed_typescript.check.site
