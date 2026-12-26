import Proofs.TypeScript.Check.FullFlowWord
import Proofs.TypeScript.Parser.FullRoleSearch
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.flow

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

private theorem case_block_eq (t : Tag) : case_block t = ok (t.view == .caseBlock) := by
  cases t <;> rfl

private theorem is_default_eq (t : Tag) : is_default t = ok (t.view == .defaultClause) := by
  cases t <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem second_loop_spec (all : Complete src x) (node : At src x h n)
    (isBlock : n.kind = .caseBlock) (i : Usize) (seen : Bool) :
    second_loop i x h seen ⦃ r => r.map (·.val) =
      (Full.AbruptCheck.clause seen ((n.childrenAt "clauses").drop i.val)).map
        (·.span.start) ⦄ := by
  rw [second_loop]
  apply WP.spec_bind (parser.full.roles.child_room_spec (k := 0#usize) (role := "clauses")
    all node (by rw [isBlock]; rfl) i)
  rintro r ⟨rel, room⟩
  generalize found : (n.childrenAt "clauses")[i.val]? = result at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp found)]
    exact (WP.spec_ok _).mpr (by cases seen <;> rfl)
  | @some k v atChild =>
    have space := room k rfl
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp found
    rw [List.drop_eq_getElem_cons inside, eq, Full.AbruptCheck.clause_step]
    apply WP.spec_bind (all.header atChild)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [is_default_eq, hdr.tag, Std.bind_ok]
    cases v.kind == .defaultClause with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨j, hj⟩
      rw [← hj]
      exact second_loop_spec all node isBlock j seen
    | true =>
      cases seen with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨j, hj⟩
        rw [← hj]
        exact second_loop_spec all node isBlock j true
      | true =>
        exact (WP.spec_ok _).mpr (congrArg some (congrArg Span.start hdr.span))
termination_by (n.childrenAt "clauses").length - i.val
decreasing_by all_goals scalar_decr_tac

private theorem second_spec (all : Complete src x) (node : At src x h n)
    (isBlock : n.kind = .caseBlock) :
    second x h ⦃ r => r.map (·.val) =
      (Full.AbruptCheck.clause false (n.childrenAt "clauses")).map (·.span.start) ⦄ := by
  have found := second_loop_spec all node isBlock 0#usize false
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at found
  exact found

theorem check_switch_using (src : Slice U8) (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (path : List Full.Ancestor) :
    check_switch src x h ⦃ r => r.map specSpan =
      Full.AbruptCheck.duplicate.run env ⟨n, path⟩ ⦄ := by
  rw [check_switch, Full.AbruptCheck.duplicate_run]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [case_block_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  split
  next on =>
    apply WP.spec_bind (second_spec all node on)
    intro found eq
    generalize Full.AbruptCheck.clause false (n.childrenAt "clauses") = duplicate at eq ⊢
    cases found with
    | none => cases duplicate <;> cases eq; exact (WP.spec_ok _).mpr rfl
    | some pos =>
      cases duplicate with
      | none => cases eq
      | some v =>
        have same : pos.val = v.span.start := Option.some.inj eq
        rw [Option.bind_some, ← same]
        exact default_range_spec src x pos env bytes kind
  next => exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.flow
