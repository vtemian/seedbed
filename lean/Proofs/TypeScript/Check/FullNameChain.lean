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
  cases tag <;> exact (WP.spec_ok _).mpr rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem act_spec {tag : Tag} (all : Complete src x) (incoming : At src x h n)
    (ht : tag.view = n.kind) (m : Mode) :
    act x h m tag ⦃ r => r.view = Full.NameChain.act m.view n ⦄ := by
  rw [act, Full.NameChain.act]
  apply WP.spec_bind (route_spec tag)
  intro code eq
  rw [ht] at eq
  rw [← eq]
  have allowed := signatures.has_spec (key := 11#usize) (role := "questionDotToken")
    all incoming rfl
  cases code <;> cases m <;> try exact (WP.spec_ok _).mpr rfl
  all_goals
    first
    | apply WP.spec_bind allowed
      rintro _ rfl
      cases n.hasRole "questionDotToken" <;> exact (WP.spec_ok _).mpr rfl
    | apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
      intro key found
      generalize n.atRole "name" = answer at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | @some info v hdr =>
        simp only [signatures.identifier_tag_eq, hdr.tag, Std.bind_ok]
        cases v.kind == .identifier <;> exact (WP.spec_ok _).mpr rfl

private theorem valid_loop_spec (all : Complete src x) (incoming : At src x h n) (m : Mode) :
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

theorem valid_spec (all : Complete src x) (incoming : At src x h n) (m : Mode) :
    valid x h m ⦃ b => b = Full.NameChain.accepts m.view n ⦄ :=
  valid_loop_spec all incoming m

end seedbed_typescript.check.name_chain
