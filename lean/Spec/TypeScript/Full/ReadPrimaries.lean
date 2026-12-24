import Spec.TypeScript.Full.ReadCombinators
import Spec.TypeScript.Full.ReadRegex
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.HeadEval

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos : Nat} {r : Rule}

private theorem eval_plain (call : Call Value) (label : Alternative r) (role : NameRole)
    (he : enabled r label ctx = true) (hl : label.val = "name") :
    Doc.eval src.entry src.bytes call ctx pos (nameLeaf label (.name .normal role)) =
      nameReply r ctx pos role.accepts (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) := by
  rw [nameLeaf, Doc.eval, ite_eq_left he, Doc.eval_mapWithContext, Doc.eval, hl]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : role.accepts t.kind = true
    · simp [nameReply, h, NameRole.accepts_ne_eof h, jsxEscape]
    · simp [nameReply, h]

private theorem eval_reference (call : Call Value) (label : Alternative r)
    (he : enabled r label ctx = true) (hl : label.val = "name") :
    Doc.eval src.entry src.bytes call ctx pos (nameLeaf label referenceToken) =
      nameReply r ctx pos (fun k => NameRole.ordinary.accepts k && ctx.permitsReference k)
        (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) := by
  rw [nameLeaf, Doc.eval, ite_eq_left he, Doc.eval_mapWithContext, referenceToken, Doc.eval, Doc.eval, hl]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : NameRole.ordinary.accepts t.kind = true
    · cases hp : ctx.permitsReference t.kind <;>
        simp [nameReply, h, NameRole.accepts_ne_eof h, jsxEscape, hp]
    · simp [nameReply, h]

theorem run_identifier_reference (d : Nat) :
    Read.run grammar src (d + 1) .identifier_reference ctx pos =
      nameReply .identifier_reference ctx pos (fun k => NameRole.ordinary.accepts k && ctx.permitsReference k)
        (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_reference (src := src) (Read.run grammar src d) ⟨"name", by decide⟩ rfl rfl

theorem run_label_identifier (d : Nat) :
    Read.run grammar src (d + 1) .label_identifier ctx pos =
      nameReply .label_identifier ctx pos (fun k => NameRole.ordinary.accepts k && ctx.permitsReference k)
        (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_reference (src := src) (Read.run grammar src d) ⟨"name", by decide⟩ rfl rfl

theorem run_binding_identifier (d : Nat) :
    Read.run grammar src (d + 1) .binding_identifier ctx pos =
      nameReply .binding_identifier ctx pos NameRole.ordinary.accepts (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_plain (src := src) (Read.run grammar src d) ⟨"name", by decide⟩ .ordinary rfl rfl

theorem run_property_identifier (d : Nat) :
    Read.run grammar src (d + 1) .property_identifier ctx pos =
      nameReply .property_identifier ctx pos NameRole.property.accepts (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_plain (src := src) (Read.run grammar src d) ⟨"name", by decide⟩ .property rfl rfl

variable {Out : Rule → Type} {call : Call Out}

theorem eval_leaf {leaf : Leaf r} (goal : Goal) (ha : leaf.active ctx) :
    Doc.eval src.entry src.bytes call ctx pos (leaf.form goal) = leaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal) := by
  rw [Leaf.form, Doc.eval, ite_eq_left ha.1, Doc.eval_mapWithContext, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos goal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = leaf.token
    · simp [Leaf.read, Leaf.hit, h, ha.2]
    · simp [Leaf.read, h]

theorem eval_leafChoices {xs : List (Leaf r)} (fallback : Form Out r Node)
    (ha : ∀ x ∈ xs, x.active ctx) {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (leafChoices xs fallback) =
      match xs.find? (fun x => t.kind == x.token) with
      | some x => x.hit ctx pos t
      | none => Doc.eval src.entry src.bytes call ctx pos fallback := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Doc.eval src.entry src.bytes call ctx pos (.choice (x.form .normal) (leafChoices xs fallback)) = _
    rw [Doc.eval, eval_leaf (src := src) _ (ha x (by simp)), hs, Leaf.read, List.find?_cons]
    by_cases h : t.kind = x.token
    · simp [h, Leaf.hit]
    · have hne : (t.kind == x.token) = false := by simp [h]
      simpa [h, hne] using ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))

theorem run_private_name (d : Nat) :
    Read.run grammar src (d + 1) .private_name ctx pos =
      privateLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_leaf (src := src) .normal (leaf := privateLeaf) ⟨rfl, by decide⟩

private theorem active_literals (ctx : Context) : ∀ x ∈ ordinaryLiterals, x.active ctx := by
  simp only [ordinaryLiterals, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩

def literalReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error d => .fail (.lexical d)
  | .ok t =>
    match ordinaryLiterals.find? (fun x => t.kind == x.token) with
    | some x => x.hit ctx pos t
    | none =>
      if t.kind = .slash ∨ t.kind = .slashAssign then
        regexLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .regex)
      else .fail .miss

theorem run_literal (d : Nat) :
    Read.run grammar src (d + 1) .literal ctx pos = literalReply src ctx pos := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos literal = _
  unfold literalReply literal
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error err =>
    simp only [leafChoices, ordinaryLiterals, List.foldr_cons, Doc.eval, Leaf.form, Form.mapWithContext, hs]
    rfl
  | ok t =>
    rw [eval_leafChoices (src := src) _ (active_literals ctx) hs, eval_leaf (src := src) _ (leaf := regexLeaf) ⟨rfl, by decide⟩]
    dsimp only
    cases ordinaryLiterals.find? (fun x => t.kind == x.token) with
    | some => rfl
    | none =>
      by_cases h : t.kind = .slash ∨ t.kind = .slashAssign
      · simp [h]
      obtain ⟨u, hu, hn⟩ := Doc.Reader.scan_regex_miss hs (mt Or.inl h) (mt Or.inr h)
      simp [h, hu, Leaf.read, show regexLeaf.token = .regex from rfl, hn]

theorem run_this_expression (d : Nat) :
    Read.run grammar src (d + 1) .this_expression ctx pos =
      thisLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_leaf (src := src) .normal (leaf := thisLeaf) ⟨rfl, by decide⟩

theorem run_super_keyword (d : Nat) :
    Read.run grammar src (d + 1) .super_keyword ctx pos =
      superLeaf.read ctx pos (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) :=
  eval_leaf (src := src) .normal (leaf := superLeaf) ⟨rfl, by decide⟩

end Spec.TypeScript.Full.Read
