import Proofs.TypeScript.Check.FullJumpTarget
import Proofs.TypeScript.Check.FullJumpDuplicate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.jump

open Spec.TypeScript
open parser.full check_stack check_view source_file

private theorem jump_eq (tag : Tag) :
    jump tag = ok (tag.view == .continueStatement || tag.view == .breakStatement) := by
  cases tag <;> rfl

private theorem continuing_eq (tag : Tag) :
    continuing tag = ok (tag.view == .continueStatement) := by
  cases tag <;> rfl

variable {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem find_spec (src : Slice U8) (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    {info : Header} (hdr : HeaderRel info n) :
    find src x h s info ⦃ r => r.map Fault.view =
      Full.JumpCheck.fault (specSource src) ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  simp only [find, jump_eq, continuing_eq, hdr.tag, flow.ambient_eq hdr, Std.bind_ok,
    Full.JumpCheck.fault, Full.JumpCheck.trigger]
  split
  next on =>
    split
    next ambient =>
      simp only [on, ambient, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr rfl
    next allowed =>
      simp only [on, Bool.eq_false_iff.mpr allowed, Bool.true_and, Bool.not_false, ↓reduceIte]
      apply WP.spec_bind (key_spec src all node)
      intro label valid
      exact target_spec all path ⟨n.kind == .continueStatement, label, false⟩ valid
  next off =>
    simp only [Bool.eq_false_iff.mpr off, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl

structure Slots.Rel (hits : Slots) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  unboundBreak : hits.unbound_break.map specSpan = Full.JumpCheck.unboundBreak.run env v
  unboundContinue : hits.unbound_continue.map specSpan = Full.JumpCheck.unboundContinue.run env v
  crossing : hits.crossing.map specSpan = Full.JumpCheck.crossing.run env v
  breakTarget : hits.break_target.map specSpan = Full.JumpCheck.breakTarget.run env v
  continueTarget : hits.continue_target.map specSpan = Full.JumpCheck.continueTarget.run env v

private theorem slots_spec {f : Option Fault} {span : text.Span}
    {env : Full.CheckEnv} {v : Full.Visit}
    (result : f.map Fault.view = Full.JumpCheck.fault env.src v)
    (hs : specSpan span = v.node.span) :
    slots f span ⦃ r => r.Rel env v ⦄ := by
  have select (want : Full.JumpFault) :
      Full.jumpError want env v =
        if f.map Fault.view == some want then some (specSpan span) else none := by
    rw [Full.JumpCheck.select, result, hs]
  have projected (out : Slots) :
      out.unbound_break.map specSpan = Full.jumpError .unboundBreak env v →
      out.unbound_continue.map specSpan = Full.jumpError .unboundContinue env v →
      out.crossing.map specSpan = Full.jumpError .crossFunction env v →
      out.break_target.map specSpan = Full.jumpError .breakTarget env v →
      out.continue_target.map specSpan = Full.jumpError .continueTarget env v →
      out.Rel env v := fun a b c d e => ⟨a, b, c, d, e⟩
  unfold slots
  rcases f with _ | (_ | _ | _ | _ | _) <;>
    apply (WP.spec_ok _).mpr <;> apply projected <;> rw [select] <;> rfl

theorem collect_spec (src : Slice U8) (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    collect src x h s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [collect]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  apply WP.spec_bind (find_spec src all node path hdr)
  intro fault result
  exact slots_spec (env := env) (v := ⟨n, Full.CheckCursor.path fs⟩)
    (by rw [bytes]; exact result) hdr.span

end seedbed_typescript.check.jump
