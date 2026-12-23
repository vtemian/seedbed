import Proofs.TypeScript.Parser.FullNamesRows
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.names

open Spec.TypeScript

def InspectSpec : Prop :=
  ∀ {src : Source} {t : Table} {table : full.Table} {n : full.Node} {v : Full.Node},
    Valid t table → decodeNode src table n = some v →
      inspect t n ⦃ s => Matches t.base.val s v ⦄

def InspectTotal : Prop :=
  ∀ (t : Table) (n : full.Node), inspect t n ⦃ _ => True ⦄

private theorem inspect_row (sound : InspectSpec) (total : InspectTotal) {src : Source}
    {t : Table} {table : full.Table} (h : Valid t table) (n : full.Node) :
    inspect t n ⦃ row => ∀ v, decodeNode src table n = some v → Matches t.base.val row v ⦄ := by
  cases hd : decodeNode src table n with
  | none =>
    apply WP.spec_mono (total t n)
    intro row _ v miss
    contradiction
  | some v =>
    apply WP.spec_mono (sound h hd)
    rintro row agree _ eq
    cases eq
    exact agree

private theorem rows_spec (sound : InspectSpec) (total : InspectTotal) {src : Source}
    (state : Parser) (root : NodeId) (base : Usize) (entries : alloc.vec.Vec Summary) (i : Usize)
    (ready : Ready src state.nodes.val ⟨base, entries⟩ i) :
    scan_loop state root base entries i ⦃ out =>
      out.1 = state ∧ out.2.1 = root ∧ (root.val < state.nodes.val.length →
        Valid ⟨base, out.2.2⟩ (decode src (state.nodes.val.take root.val))) ⦄ := by
  unfold scan_loop
  split
  · dsimp only
    split
    · have hi : i.val < state.nodes.val.length := by scalar_tac
      have room : entries.val.length < Usize.max := by
        have size : base.val + entries.val.length = i.val := ready.size
        scalar_tac
      step as ⟨n, hn⟩
      step with inspect_row (src := src) sound total ready.valid n as ⟨row, good⟩
      step with alloc.vec.Vec.push_spec entries row room as ⟨out, pushed⟩
      step as ⟨j, hj⟩
      rw [hn] at good
      exact rows_spec sound total state root base out j (ready.advance hi hj pushed good)
    · rw [WP.spec_ok]
      exact ⟨rfl, rfl, fun bound => False.elim (by scalar_tac)⟩
  · rw [WP.spec_ok]
    exact ⟨rfl, rfl, fun _ => ready.prefix root (by scalar_tac)⟩
termination_by state.nodes.val.length - i.val
decreasing_by scalar_decr_tac

private theorem scan_result (sound : InspectSpec) (total : InspectTotal) (src : Source)
    (state : Parser) (base : Usize) (root : NodeId) :
    scan state base root ⦃ r => ∀ v, Means src state root v → Agrees base.val r v.completeNames ⦄ := by
  unfold scan
  apply WP.spec_bind (rows_spec sound total state root base (alloc.vec.Vec.new Summary) base
    (Ready.initial src state.nodes.val base))
  rintro ⟨out, id, entries⟩ ⟨hs, hi, ready⟩
  change out = state at hs
  change id = root at hi
  subst out id
  apply WP.spec_bind (Parser.node_spec state root)
  intro found lookupNode
  cases found with
  | none =>
    rw [WP.spec_ok]
    intro v good
    obtain ⟨_, hit, _⟩ := good.lookup
    rw [hit] at lookupNode
    contradiction
  | some n =>
    obtain ⟨row, eq, _⟩ := file.result_of_spec (total ⟨base, entries⟩ n)
    simp only [eq, Std.bind_ok, WP.spec_ok]
    intro v good
    obtain ⟨node, hit, decoded⟩ := good.lookup
    rw [hit] at lookupNode
    cases lookupNode
    have result := sound (ready good.lt) decoded
    rw [eq, WP.spec_ok] at result
    exact result.1

theorem scan_spec (sound : InspectSpec) (total : InspectTotal) {src : Source} {state : Parser}
    {root : NodeId} {v : Full.Node} (base : Usize) (good : Means src state root v) :
    scan state base root ⦃ s => Agrees base.val s v.completeNames ⦄ :=
  WP.spec_mono (scan_result sound total src state base root) (fun _ answer => answer v good)

theorem checkpoint_eq (state : Parser) : checkpoint state = ok state.nodes.len := rfl

theorem checkpoint_spec (state : Parser) :
    checkpoint state ⦃ base => base.val = state.nodes.val.length ⦄ := by
  rw [checkpoint_eq, WP.spec_ok]
  rfl

theorem complete_spec (sound : InspectSpec) (total : InspectTotal) {src : Source} {state : Parser}
    {root : NodeId} {v : Full.Node} (base : Usize) (good : Means src state root v) :
    complete state base root ⦃ b => b = v.completeNames ⦄ := by
  unfold complete
  apply WP.spec_bind (scan_spec sound total base good)
  intro status agree
  cases status with
  | Present | Missing =>
    rw [WP.spec_ok]
    exact Eq.symm agree
  | Earlier =>
    apply WP.spec_bind (scan_spec sound total 0#usize good)
    intro other exactResult
    have zero := Agrees.exact_zero exactResult
    cases other <;> exact (WP.spec_ok _).mpr zero

end seedbed_typescript.parser.full.names
