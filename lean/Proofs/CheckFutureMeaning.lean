import Proofs.CheckBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem meaning_expr {v : View} {e : Spec.Node} {sp : Spec.Span} {k : Nat} {id : tree.NodeId}
    (h : meaning v (k + 1) id = some (.expr e sp)) :
    ∃ nd value, v.nodes[id.val]? = some nd ∧ nd.kind = .Stmt (.Expr value) ∧
      meaning v k value = some e := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    exact ⟨_, _, rfl, rfl, h.1⟩

theorem meaning_from {v : View} {m' : Option Spec.Span} {ns : List Spec.Node} {l : Nat} {sp : Spec.Span} {k : Nat} {id : tree.NodeId}
    (h : meaning v (k + 1) id = some (.importFrom m' ns l sp)) :
    ∃ nd m names lvl lv, v.nodes[id.val]? = some nd ∧ nd.kind = .Stmt (.ImportFrom m names lvl) ∧
      lvl = some lv ∧ m' = m.map specSpan ∧ l = lv.val ∧
      ∃ ids, slice v.lists names.start.val names.len.val = some ids ∧ ids.mapM (meaning v k) = some ns := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨lv, h1, ⟨ids, h2, h3⟩, h4, h5, -⟩ := h
    exact ⟨_, _, _, _, lv, rfl, rfl, h1, h4.symm, h5.symm, ids, h2, h3⟩

theorem meaning_const {v : View} {c : Spec.Constant} {sp : Spec.Span} {k : Nat} {id : tree.NodeId}
    (h : meaning v (k + 1) id = some (.constant c sp)) :
    ∃ nd lit x, v.nodes[id.val]? = some nd ∧ nd.kind = .Expr (.Constant lit x) ∧
      constantOf lit.kind = some c := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    exact ⟨_, _, _, rfl, rfl, h.1⟩

theorem meaning_alias {v : View} {t : Spec.Span} {a : Option Spec.Span} {sp : Spec.Span} {k : Nat} {id : tree.NodeId}
    (h : meaning v (k + 1) id = some (.importAlias t a sp)) :
    ∃ nd al, v.nodes[id.val]? = some nd ∧ nd.kind = .Alias al ∧ t = specSpan al.name := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    exact ⟨_, _, rfl, rfl, h.1.symm⟩

theorem meaning_module {v : View} {ns : List Spec.Node} {k : Nat} {id : tree.NodeId}
    (h : meaning v (k + 1) id = some (.module ns)) :
    ∃ nd body ti, v.nodes[id.val]? = some nd ∧ nd.kind = .Mod (.Module body ti) ∧
      ∃ ids, slice v.lists body.start.val body.len.val = some ids ∧ ids.mapM (meaning v k) = some ns := by
  unfold meaning at h
  cases hn : v.nodes[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> rename_i x <;> cases x <;> simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ids, h1, h2⟩ := h
    exact ⟨_, _, _, rfl, rfl, ids, h1, h2⟩

theorem forward_expr {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node} {value : tree.NodeId}
    {n : Spec.Node} (hn : v.nodes[id.val]? = some nd) (hk : nd.kind = .Stmt (.Expr value))
    (h : meaning v (k + 1) id = some n) :
    ∃ e sp, n = .expr e sp ∧ meaning v k value = some e := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  simp [Option.map_eq_some_iff] at h
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, _, h2.symm, h1⟩

theorem forward_from {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node}
    {m : Option text.TextRange} {names : tree.NodeList} {lvl : Option U32} {n : Spec.Node}
    (hn : v.nodes[id.val]? = some nd) (hk : nd.kind = .Stmt (.ImportFrom m names lvl))
    (h : meaning v (k + 1) id = some n) :
    ∃ lv ns sp, lvl = some lv ∧ n = .importFrom (m.map specSpan) ns lv.val sp ∧
      ∃ ids, slice v.lists names.start.val names.len.val = some ids ∧
        ids.mapM (meaning v k) = some ns := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  cases lvl with
  | none => simp at h
  | some lv =>
    cases hm : (slice v.lists names.start.val names.len.val).bind (fun ids => ids.mapM (meaning v k)) with
    | none => simp [hm] at h
    | some ns =>
      simp [hm] at h
      obtain ⟨ids, h2, h3⟩ := Option.bind_eq_some_iff.mp hm
      exact ⟨lv, ns, _, rfl, h.symm, ids, h2, h3⟩

theorem forward_alias {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node} {al : tree.Alias}
    {n : Spec.Node} (hn : v.nodes[id.val]? = some nd) (hk : nd.kind = .Alias al)
    (h : meaning v (k + 1) id = some n) :
    ∃ a sp, n = .importAlias (specSpan al.name) a sp := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  simp at h
  exact ⟨_, _, h.symm⟩

theorem forward_const {v : View} {k : Nat} {id : tree.NodeId} {nd : tree.Node} {lit : tree.Literal}
    {x : Option tree.Literal} {n : Spec.Node} (hn : v.nodes[id.val]? = some nd)
    (hk : nd.kind = .Expr (.Constant lit x)) (h : meaning v (k + 1) id = some n) :
    ∃ c sp, constantOf lit.kind = some c ∧ n = .constant c sp := by
  unfold meaning at h
  rw [hn] at h
  rcases nd with ⟨kind, range⟩
  simp only at hk h
  subst hk
  simp [Option.map_eq_some_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, _, h1, h2.symm⟩

end seedbed_python.checkpass
