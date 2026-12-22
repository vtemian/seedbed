import Spec.TypeScript.Eval
import Spec.TypeScript.Graph
import Spec.TypeScript.JSDocRead

namespace Spec.TypeScript.Initial.Graph

private theorem append_ok {r : Rule} {x y : Except String (Info r)} {info : Info r}
    (h : (do
      let a ← x
      let b ← y
      return a.append b) = .ok info) :
    ∃ a b, x = .ok a ∧ y = .ok b ∧ info = a.append b := by
  cases x with
  | error => cases h
  | ok a =>
    cases y with
    | error => cases h
    | ok b =>
      cases h
      exact ⟨a, b, rfl, rfl, rfl⟩

private theorem tag_edges {Out : Rule → Type} {r : Rule} {α : Type}
    {owner : Option (Alternative r)} {path : List Step} {info : Info r}
    {name : Alternative r} {a : Form Out r α} (h : inspect owner path (.tag name a) = .ok info) :
    ∃ sub, inspect (some name) path a = .ok sub ∧ sub.edges = info.edges := by
  rw [inspect] at h
  split at h
  · cases h
  · cases ht : inspect (some name) path a with
    | error => rw [ht] at h; cases h
    | ok part =>
      simp only [ht, bind, Except.bind] at h
      split at h
      · cases h
      · cases h
        exact ⟨part, rfl, rfl⟩

theorem eval_inJSDoc_congr {Out : Rule → Type} {r : Rule} {α : Type}
    {owner : Option (Alternative r)} {path : List Step} {info : Info r}
    {a : Form Out r α} {left right : Call Out}
    (h : inspect owner path a = .ok info)
    (agrees : ∀ e ∈ info.edges, ∀ s, e.target = .ref s → left s = right s)
    (src : Source) (ctx : Context) (p : Nat) (entry : Option Nat) :
    eval src left ctx p (a.inJSDoc entry) = eval src right ctx p (a.inJSDoc entry) := by
  induction a generalizing owner path info ctx p with
  | here | context | source | numberAhead | stringAhead | malformedToken => cases entry <;> rfl
  | peek g | tok g _ | name g _ => cases entry <;> cases g <;> rfl
  | ref s =>
    cases owner with
    | none => cases h
    | some label =>
      cases h
      have he := agrees ⟨label, path, .ref s⟩ (by simp) s rfl
      cases entry <;> exact congrFun (congrFun he ctx) p
  | seq a b ia ib | scopedSeq _ a b ia ib | choice a b ia ib | suffix _ a b ia ib =>
    rw [inspect] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := append_ok h
    have ha := ia hx (fun e he => agrees e (List.mem_append_left _ he)) ctx p
    have hb := ib hy (fun e he => agrees e (List.mem_append_right _ he))
    cases entry <;> simp only [Form.inJSDoc, Form.jsdoc] at ha hb ⊢ <;>
      rw [eval, eval, ha] <;> simp only [hb]
  | tag name a ih =>
    obtain ⟨sub, hs, he⟩ := tag_edges h
    rw [← he] at agrees
    have ha := ih hs agrees ctx p
    cases entry <;> simp only [Form.inJSDoc, Form.jsdoc] at ha ⊢ <;> rw [eval, eval, ha]
  | within scope a ih =>
    rw [inspect] at h
    cases entry <;> exact ih h agrees (ctx.enter scope) p
  | map _ _ ih | guard _ _ ih | validate _ _ ih | look _ ih | attempt _ ih | cut _ ih
  | observe _ ih | many _ ih | through _ _ ih =>
    rw [inspect] at h
    have ha := ih h agrees ctx
    cases entry <;> simp only [Form.inJSDoc, Form.jsdoc] at ha ⊢ <;>
      rw [eval, eval] <;> simp only [ha]

theorem eval_congr {Out : Rule → Type} {r : Rule} {α : Type}
    {owner : Option (Alternative r)} {path : List Step} {info : Info r}
    {a : Form Out r α} {left right : Call Out}
    (h : inspect owner path a = .ok info)
    (agrees : ∀ e ∈ info.edges, ∀ s, e.target = .ref s → left s = right s)
    (src : Source) (ctx : Context) (p : Nat) :
    eval src left ctx p a = eval src right ctx p a :=
  eval_inJSDoc_congr h agrees src ctx p none

end Spec.TypeScript.Initial.Graph
