import Spec.TypeScript.EvalScope
import Spec.TypeScript.Full.Grammar
import Spec.TypeScript.Lexical.RegexGoal

namespace Spec.TypeScript.Full

open Initial

variable {Out : Rule → Type} {r : Rule} {src : Source} {call : Call Out} {ctx : Context} {pos : Nat}

private def keywordFields : (layout : List Slot) → Option (Fields Node layout)
  | [] => some .nil
  | _ :: _ => none

def keywordNode (entry : Option (Leaf r)) (span : Span) (flags : Flags) : Option Node :=
  entry.bind fun x =>
    (keywordFields x.kind.layout).map fun fs => .mk span x.kind fs flags

theorem keywordNode_span {entry : Option (Leaf r)} {span : Span} {flags : Flags} {n : Node}
    (h : keywordNode entry span flags = some n) : n.span = span := by
  unfold keywordNode at h
  obtain ⟨_, _, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  rfl

def Leaf.hit (leaf : Leaf r) (ctx : Context) (pos : Nat) (t : Token) : Reply Node :=
  .hit (Node.inContext ctx t.span leaf.kind (leaf.fields t)) t.span.stop
    ⟨[t], [⟨r, leaf.label.val, pos, t.span.stop⟩]⟩

def Leaf.read (leaf : Leaf r) (ctx : Context) (pos : Nat) : ScanResult → Reply Node
  | .error d => .fail (.lexical d)
  | .ok t => if t.kind = leaf.token then leaf.hit ctx pos t else .fail .miss

def Leaf.active (leaf : Leaf r) (ctx : Context) : Prop :=
  enabled r leaf.label ctx = true ∧ leaf.token ≠ .eof

theorem eval_leaf {leaf : Leaf r} (goal : Goal) (ha : leaf.active ctx) :
    eval src call ctx pos (leaf.form goal) = leaf.read ctx pos (scan src pos goal ctx.mode) := by
  rw [Leaf.form, eval, ite_eq_left ha.1, eval_mapWithContext, eval]
  cases scan src pos goal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = leaf.token
    · simp [Leaf.read, Leaf.hit, h, ha.2]
    · simp [Leaf.read, h]

theorem eval_leafChoices {xs : List (Leaf r)} (fallback : Form Out r Node)
    (ha : ∀ x ∈ xs, x.active ctx) {t : Token} (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (leafChoices xs fallback) =
      match xs.find? (fun x => t.kind == x.token) with
      | some x => x.hit ctx pos t
      | none => eval src call ctx pos fallback := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change eval src call ctx pos (.choice (x.form .normal) (leafChoices xs fallback)) = _
    rw [eval, eval_leaf _ (ha x (by simp)), hs, Leaf.read, List.find?_cons]
    by_cases h : t.kind = x.token
    · simp [h, Leaf.hit]
    · have hne : (t.kind == x.token) = false := by simp [h]
      simpa [h, hne] using ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))

theorem run_private_name (d : Nat) :
    run grammar src (d + 1) .private_name ctx pos =
      privateLeaf.read ctx pos (scan src pos .normal ctx.mode) :=
  eval_leaf .normal (leaf := privateLeaf) ⟨rfl, by decide⟩

theorem ordinaryLiterals_distinct : (ordinaryLiterals.map Leaf.token).Nodup := by decide +kernel

private theorem active_literals (ctx : Context) : ∀ x ∈ ordinaryLiterals, x.active ctx := by
  simp only [ordinaryLiterals, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩

def literalReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error d => .fail (.lexical d)
  | .ok t =>
    match ordinaryLiterals.find? (fun x => t.kind == x.token) with
    | some x => x.hit ctx pos t
    | none =>
      if t.kind = .slash ∨ t.kind = .slashAssign then
        regexLeaf.read ctx pos (scan src pos .regex ctx.mode)
      else .fail .miss

theorem run_literal (d : Nat) :
    run grammar src (d + 1) .literal ctx pos = literalReply src ctx pos := by
  change eval src (run grammar src d) ctx pos literal = _
  unfold literalReply literal
  cases hs : scan src pos .normal ctx.mode with
  | error err =>
    simp only [leafChoices, ordinaryLiterals, List.foldr_cons, eval, Leaf.form, Form.mapWithContext, hs]
    rfl
  | ok t =>
    rw [eval_leafChoices _ (active_literals ctx) hs, eval_leaf _ (leaf := regexLeaf) ⟨rfl, by decide⟩]
    dsimp only
    cases ordinaryLiterals.find? (fun x => t.kind == x.token) with
    | some => rfl
    | none =>
      by_cases h : t.kind = .slash ∨ t.kind = .slashAssign
      · simp [h]
      obtain ⟨u, hu, hn⟩ := scan_regex_miss hs (mt Or.inl h) (mt Or.inr h)
      simp [h, hu, Leaf.read, show regexLeaf.token = .regex from rfl, hn]

end Spec.TypeScript.Full
