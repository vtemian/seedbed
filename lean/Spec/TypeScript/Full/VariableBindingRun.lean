import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.SpreadRun
import Spec.TypeScript.Suffix

namespace Spec.TypeScript.Full

open Initial

def variableValue (ctx : Context) (id : Node) (bang ty init : Option Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨id.span.start, stop⟩ .variableDeclaration
    (.child id (.optional bang (.optional ty (.optional init .nil))))

def variableInit (call : Call Value) (ctx : Context) (id : Node) (bang ty : Option Node)
    (pos : Nat) : Reply Node :=
  bindReply (optReply pos (call .initializer ctx pos)) fun init stop =>
    .hit (variableValue ctx id bang ty init stop) stop {}

def variableType (call : Call Value) (ctx : Context) (id : Node) (bang : Option Node)
    (pos : Nat) : Reply Node :=
  bindReply (optReply pos (call .annotation ctx pos)) (variableInit call ctx id bang)

def variableAfterName (call : Call Value) (ctx : Context) (allowBang : Bool) (id : Node)
    (pos : Nat) : Reply Node :=
  if allowBang && ctx.flags.allowIn && id.kind == .identifier then
    bindReply (optReply pos (call .definite_assignment ctx pos)) (variableType call ctx id)
  else variableType call ctx id none pos

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d stop : Nat}
  {extra : Rule → Bool} {v : Node} {tr : Derivation}

theorem eval_variableBinding {r : Rule} (allowBang : Bool) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (variableBinding allowBang) =
      bindReply (call .binding_name ctx pos) (variableAfterName call ctx allowBang) := by
  simp only [variableBinding, Doc.eval_importMap, Doc.eval_seq, Doc.eval_suffix, Doc.eval_ref,
    Doc.eval_opt, Doc.eval_here, bindReply_assoc, bindReply_pure]
  congr 1
  funext id q
  simp only [variableAfterName]
  split <;> simp only [bindReply_assoc, bindReply_pure] <;> rfl

theorem run_incremental_variable_declaration (d : Nat) (on : extra .variable_declaration = true) :
    Read.run (incremental extra) src (d + 1) .variable_declaration ctx pos =
      let call := Read.run (incremental extra) src d
      markReply .variable_declaration "binding" pos
        (bindReply (call .binding_name ctx pos) (variableAfterName call ctx true)) := by
  rw [Read.incremental_step (body := variableDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos variableDeclaration = _
  rw [variableDeclaration, Doc.eval_tag, ite_eq_left (by rfl), eval_variableBinding (src := src)]

private theorem from_choice {r : Rule} {a b : Body r Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos (.choice a b) = .hit v stop tr) :
    Doc.eval src.entry src.bytes call ctx pos a = .hit v stop tr ∨ Doc.eval src.entry src.bytes call ctx pos b = .hit v stop tr := by
  rw [Doc.eval_choice] at hit
  cases h : Doc.eval src.entry src.bytes call ctx pos a with
  | hit => rw [h] at hit; exact .inl hit
  | fail why => cases why <;> rw [h] at hit <;> first | exact .inr hit | cases hit

theorem binding_name_lhs (hit : Read.run (incremental extra) src d .binding_name ctx pos =
    .hit v stop tr) : v.kind.isLeftHandSide = (v.kind == .identifier) := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases full
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos bindingName = _ at full
    rw [bindingName] at full
    rcases from_choice full with name | pattern
    · obtain ⟨_, _, h, _⟩ := Doc.eval_tag_hit.mp name
      rw [Doc.eval_ref] at h
      cases d with
      | zero => cases h
      | succ d =>
        change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos bindingIdentifier = _ at h
        obtain ⟨_, _, inner, _⟩ := Doc.eval_tag_hit.mp h
        obtain ⟨_, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp inner
        rfl
    rcases from_choice pattern with a | b
    · obtain ⟨_, _, h, _⟩ := Doc.eval_tag_hit.mp a
      rw [Doc.eval_ref] at h
      cases d with
      | zero => cases h
      | succ d =>
        change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos arrayBindingPattern = _ at h
        obtain ⟨_, _, inner, _⟩ := Doc.eval_tag_hit.mp h
        obtain ⟨_, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp inner
        rfl
    · obtain ⟨_, _, h, _⟩ := Doc.eval_tag_hit.mp b
      rw [Doc.eval_ref] at h
      cases d with
      | zero => cases h
      | succ d =>
        change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos objectBindingPattern = _ at h
        obtain ⟨_, _, inner, _⟩ := Doc.eval_tag_hit.mp h
        obtain ⟨_, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp inner
        rfl

end Spec.TypeScript.Full
