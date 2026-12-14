import Proofs.Parser.ImportAsName
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def NameVal : Spec.Res Spec.Value → Prop
  | .ok (.val (.node v)) _ => ∃ sp, v = .name .Load sp
  | _ => True

theorem dottedNameAction_name (sp : Spec.Span) (t : Spec.PTree Spec.Value) (v : Spec.Node)
    (h : Spec.dottedNameAction sp t = .node v) : v = .name .Load sp := by
  unfold Spec.dottedNameAction at h
  split at h <;> simp_all

theorem growLoop_inv (P : Spec.Res Spec.Value → Prop)
    (round : Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    (hr : ∀ b r, round b = some r → P r) (_hf : P .fail) (he : P .error) :
    ∀ k best be r, P best → Spec.growLoop round k best be = some r → P r := by
  intro k
  induction k with
  | zero => intro best be r _ h; simp [Spec.growLoop] at h
  | succ k ih =>
    intro best be r hb h
    simp only [Spec.growLoop] at h
    cases h0 : round best with
    | none => simp [h0] at h
    | some res =>
      rw [h0] at h
      cases res with
      | ok t q =>
        simp only [Option.bind_some] at h
        by_cases hq : be < q
        · simp only [hq, ↓reduceIte] at h
          exact ih _ _ r (hr _ _ h0) h
        · simp only [hq, ↓reduceIte] at h
          cases h; exact hb
      | fail => simp at h; subst h; exact hb
      | cutFail => simp at h; subst h; exact hb
      | error => simp at h; subst h; exact he

theorem dotted_name_run_name (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n p : Nat)
    (r : Spec.Res Spec.Value)
    (h : Spec.run (Spec.grammar st) src toks n [] p .dotted_name = some r) : NameVal r := by
  cases n with
  | zero => simp [Spec.run] at h
  | succ n =>
    have hl : (Spec.grammar st).leftRec .dotted_name = true := by
      simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]
    have hd : (Spec.grammar st).leader .dotted_name = some .dotted_name := by
      simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader]
    simp only [Spec.run, hd, hl, ↓reduceIte] at h
    refine growLoop_inv NameVal _ ?_ trivial trivial (toks.length + 1) .fail p r trivial h
    intro b r' hr'
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    cases x with
    | ok t q =>
      simp only [Spec.ruleRes, NameVal]
      have hact : (Spec.grammar st).action src toks .dotted_name p q t =
          Spec.dottedNameAction (Spec.extra toks p q) t := by
        simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction]
      rw [hact]
      cases hx : Spec.dottedNameAction (Spec.extra toks p q) t <;>
        first | exact ⟨_, dottedNameAction_name _ _ _ hx⟩ | trivial
    | fail => trivial
    | cutFail => trivial
    | error => trivial

theorem dotted_name_specans_name (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (v : Spec.Node) (h : SpecAns st src toks .dotted_name p (.matched (.node v) q)) :
    ∃ sp, v = .name .Load sp := by
  obtain ⟨n0, hn⟩ := h
  have h1 := hn n0 (Nat.le_refl _)
  simp only [Spec.parseRule, Option.map_eq_some_iff] at h1
  obtain ⟨r, hr, hro⟩ := h1
  have hnv := dotted_name_run_name st src toks n0 p r hr
  cases r with
  | ok t q' =>
    cases t with
    | val x =>
      cases x with
      | node v' =>
        simp only [Spec.Res.outcome, Spec.Outcome.matched.injEq, Spec.Value.node.injEq] at hro
        obtain ⟨rfl, -⟩ := hro
        exact hnv
      | nodes _ => simp [Spec.Res.outcome] at hro
      | none => simp [Spec.Res.outcome] at hro
      | _ => simp [Spec.Res.outcome] at hro
    | _ => simp [Spec.Res.outcome] at hro
  | _ => simp [Spec.Res.outcome] at hro

theorem means_name_span {v : View} {k : Nat} {id : tree.NodeId} {sp : Spec.Span}
    (c : Spec.ExprContext) (h : meaning v k id = some (.name c sp)) :
    ∃ nd, v.nodes[id.val]? = some nd ∧ sp = specSpan nd.range := by
  cases k with
  | zero => simp [meaning] at h
  | succ k =>
    rw [meaning] at h
    split at h
    · simp at h
    · rename_i nd hv
      refine ⟨nd, hv, ?_⟩
      rcases nd with ⟨kind, range⟩
      dsimp only at h ⊢
      split at h <;> simp [specSpan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      first | done | (obtain ⟨_, rfl⟩ := h; rfl)

theorem node_text_range_at (h32 : U32.max < Usize.max) (s : Parser) (id : tree.NodeId) (nd : tree.Node)
    (h : (viewOf s).nodes[id.val]? = some nd) :
    action.node_text_range s id ⦃ v => v = nd.range ⦄ := by
  unfold action.node_text_range
  have h' : s.arena.nodes.val[id.val]? = some nd := h
  obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.mp h'
  step*

theorem node_text_range_name (h32 : U32.max < Usize.max) (s : Parser) (id : tree.NodeId) (sp : Spec.Span) (c : Spec.ExprContext)
    (h : Means (viewOf s) id (.name c sp)) :
    action.node_text_range s id ⦃ v => specSpan v = sp ⦄ := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨nd, hnd, hsp⟩ := means_name_span c hk
  exact WP.spec_mono (node_text_range_at h32 s id nd hnd) (fun v hv => by rw [hv, hsp])

end seedbed_python.parser
