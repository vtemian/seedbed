import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {r : Rule} {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {s : TypeSeries} {first leading more : Alternative r} {member : Body r Node}
  {t : Token} {value head : Node} {tr : Derivation} {lead : Option Token} {rest : List Node}

theorem TypeSeries.build_flat (s : TypeSeries) (multiple : lead ≠ none ∨ rest ≠ []) :
    let span : Span := ⟨(lead.map (·.span.start)).getD head.span.start, stop⟩
    let types : Items Node := ⟨⟨pos, stop⟩, head :: rest, false⟩
    s.build ctx pos lead head rest stop = match s with
      | .union => Node.inContext ctx span .unionType (.many types .nil)
      | .intersection => Node.inContext ctx span .intersectionType (.many types .nil) := by
  cases lead <;> cases rest <;> first | rfl | simp at multiple

theorem TypeSeries.build_children (s : TypeSeries) (multiple : lead ≠ none ∨ rest ≠ []) :
    (s.build ctx pos lead head rest stop).children = head :: rest := by
  rw [s.build_flat multiple]
  cases s <;> simp [Node.inContext, Node.children, Fields.children]

theorem TypeSeries.build_singleton (s : TypeSeries) :
    s.build ctx pos lead head rest stop = head ↔ lead = none ∧ rest = [] := by
  constructor
  · intro eq
    by_cases multi : lead ≠ none ∨ rest ≠ []
    · exfalso
      have mem : head ∈ (s.build ctx pos lead head rest stop).children := by
        rw [s.build_children multi]
        simp
      rw [eq] at mem
      exact Nat.lt_irrefl _ (Node.child_lt mem)
    grind
  · rintro ⟨rfl, rfl⟩
    rfl

theorem missingConstituent_strict (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos (missingConstituent (r := r) s) = .fail .miss := by
  simp [missingConstituent, missingTypeAt, eval, strict]

theorem TypeSeries.next_hit (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (s.next member) = .hit (t, value) stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = s.token ∧
      ∃ inner, eval src call ctx t.span.stop member = .hit value stop inner ∧
        tr = { inner with tokens := t :: inner.tokens } := by
  obtain ⟨_, _, inner, ht, hm, rfl⟩ := eval_seq_hit.mp hit
  obtain ⟨hs, hk, rfl, rfl⟩ := normalToken_hit ht
  rw [eval_cut_hit, eval_choice, missingConstituent_strict strict] at hm
  exact ⟨hs, hk, inner, hm, rfl⟩

theorem TypeSeries.start_hit
    (hit : eval src call ctx pos (s.start first leading member) = .hit (lead, head) stop tr) :
    ∃ inner, match lead with
      | none => eval src call ctx pos member = .hit head stop inner ∧
          tr = { inner with marks := ⟨r, first.val, pos, stop⟩ :: inner.marks }
      | some t => eval src call ctx pos (s.next member) = .hit (t, head) stop inner ∧
          tr = { inner with marks := ⟨r, leading.val, pos, stop⟩ :: inner.marks } := by
  rw [TypeSeries.start, eval] at hit
  split at hit
  · obtain ⟨_, inner, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨_, ha, eq⟩ := eval_map_hit.mp hm
    cases eq
    exact ⟨inner, ha, rfl⟩
  · obtain ⟨_, inner, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨_, _⟩, ha, eq⟩ := eval_map_hit.mp hm
    cases eq
    exact ⟨inner, ha, rfl⟩

theorem TypeSeries.tail_hit
    (hit : eval src call ctx pos (s.tail more member) = .hit value stop tr) :
    ∃ t inner, eval src call ctx pos (s.next member) = .hit (t, value) stop inner ∧
      tr = { inner with marks := ⟨r, more.val, pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, inner, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, _⟩, ha, rfl⟩ := eval_map_hit.mp hm
  exact ⟨t, inner, ha, rfl⟩

theorem typeSeries_hit
    (hit : eval src call ctx pos (typeSeries s first leading more member) = .hit value stop tr) :
    ∃ lead head q initial rest later,
      eval src call ctx pos (s.start first leading member) = .hit (lead, head) q initial ∧
      Repeated (fun p => eval src call ctx p (s.tail more member)) q rest stop later ∧
      value = s.build ctx pos lead head rest stop ∧ tr = initial.append later := by
  obtain ⟨⟨_, ⟨lead, head⟩, rest, _⟩, hs, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨_, _, _, hp, h, rfl⟩ := eval_seq_hit.mp hs
  obtain ⟨q, initial, _, ha, ht, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨_, later, _, hm, he, rfl⟩ := eval_seq_hit.mp ht
  rw [eval_here] at hp he
  cases hp
  cases he
  exact ⟨lead, head, q, initial, rest, later, ha, (eval_many_hit.mp hm).2, rfl,
    by simp [Derivation.append]⟩

end Spec.TypeScript.Full
