import Proofs.TypeScript.Check.FullMethodObject
import Spec.TypeScript.Full.CheckNameChain
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.name_chain

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

def Mode.view : Mode → Full.NameChain.Mode
  | .Entity => .entity
  | .Decorator => .decorator
  | .Receiver => .receiver

def Route.view : Route → Full.NameChain.Route
  | .Leaf => .leaf
  | .Property => .property
  | .Wrapper => .wrapper
  | .Call => .call
  | .Other => .other

def Action.view : Action → Full.NameChain.Action
  | .Done b => .done b
  | .Next m => .next m.view

private theorem route_spec (tag : Tag) :
    route tag ⦃ r => r.view = Full.NameChain.route tag.view ⦄ := by
  cases tag <;> simp only [route, signatures.identifier_tag, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

variable {src : Source} {x : SourceFile}

private theorem optional_spec {h : Handle} {n : Full.Node} (all : Complete src x)
    (incoming : At src x h n) :
    (do
      let b ← signatures.has x h 11#usize
      if b then ok (Action.Done false) else ok (Action.Next Mode.Receiver))
      ⦃ r => r.view = if n.hasRole "questionDotToken" then .done false else .next .receiver ⦄ := by
  apply WP.spec_bind (signatures.has_spec (key := 11#usize) (role := "questionDotToken")
    all incoming rfl)
  rintro _ rfl
  cases n.hasRole "questionDotToken" <;> exact (WP.spec_ok _).mpr rfl

private theorem entity_spec {h : Handle} {n : Full.Node} (all : Complete src x)
    (incoming : At src x h n) :
    (do
      let o ← roles.read x h 4#usize
      match o with
      | none => ok (Action.Done false)
      | some key =>
        let b ← signatures.identifier_tag key.tag
        if b then ok (Action.Next Mode.Entity) else ok (Action.Done false))
      ⦃ r => r.view = if (n.atRole "name").any (·.kind == .identifier) then .next .entity
        else .done false ⦄ := by
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
  intro key found
  generalize n.atRole "name" = answer at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some info v hdr =>
    simp only [signatures.identifier_tag_eq, hdr.tag, Std.bind_ok, Option.any]
    by_cases hit : (v.kind == .identifier) = true
    · simp only [hit, ↓reduceIte]
      exact (WP.spec_ok _).mpr rfl
    · simp only [hit, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr rfl

private theorem act_spec {h : Handle} {n : Full.Node} {tag : Tag} (all : Complete src x)
    (incoming : At src x h n) (ht : tag.view = n.kind) (m : Mode) :
    act x h m tag ⦃ r => r.view = Full.NameChain.act m.view n ⦄ := by
  rw [act.eq_def, Full.NameChain.act.eq_def]
  apply WP.spec_bind (route_spec tag)
  intro code eq
  rw [ht] at eq
  rw [← eq]
  cases code with
  | Leaf | Wrapper | Other => cases m <;> exact (WP.spec_ok _).mpr rfl
  | Property =>
    cases m with
    | Entity => exact entity_spec all incoming
    | Decorator | Receiver => exact optional_spec all incoming
  | Call =>
    cases m with
    | Decorator => exact optional_spec all incoming
    | Entity | Receiver => exact (WP.spec_ok _).mpr rfl

private theorem valid_loop_spec {h : Handle} {n : Full.Node} (all : Complete src x) (incoming : At src x h n) (m : Mode) :
    valid_loop h x m ⦃ b => b = Full.NameChain.accepts m.view n ⦄ := by
  rw [valid_loop, Full.NameChain.unroll]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, hdr⟩
  apply WP.spec_bind (act_spec all incoming hdr.tag m)
  intro action eq
  rw [← eq]
  cases action with
  | Done => exact (WP.spec_ok _).mpr rfl
  | Next next =>
    apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression")
      all incoming rfl)
    intro got found
    change _ ⦃ b => b = (n.atRole "expression").any (Full.NameChain.accepts next.view) ⦄
    generalize hit : n.atRole "expression" = expr at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some present => exact valid_loop_spec all present next
termination_by sizeOf n
decreasing_by exact Full.NameChain.smaller hit

theorem valid_spec {h : Handle} {n : Full.Node} (all : Complete src x) (incoming : At src x h n) (m : Mode) :
    valid x h m ⦃ b => b = Full.NameChain.accepts m.view n ⦄ :=
  valid_loop_spec all incoming m

end seedbed_typescript.check.name_chain
