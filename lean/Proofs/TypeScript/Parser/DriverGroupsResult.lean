import Proofs.TypeScript.Parser.DriverParameterGroups
import Proofs.TypeScript.Parser.DriverGroupsChunk
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.groups

open Spec.TypeScript

abbrev read (src : Slice U8) (q : full.Request) (ctx : Initial.Context) :=
  Full.modifierGroupsReply (specSource src) q.depth.val Full.driverRules
    (ctx.enter .parameterModifiers) q.pos.val

abbrev outcome (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context) :=
  nodePost src s (Full.parameterAfterGroups (specSource src)
    (Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val) ctx q.pos.val
    (read src q ctx))

structure Setup (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context) :
    Prop where
  hm : ctx.mode = specMode s.mode
  hc : q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src q.depth.val

abbrev child (q : full.Request) (ctx : Initial.Context) (pos : Usize) : full.Request :=
  ⟨pos, q.depth, full.project (ctx.enter .parameterModifiers)⟩

abbrev recorded (s t : full.Parser) (tr : Initial.Derivation) :=
  t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens

variable {src : Slice U8} {s t u : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {a : full.Items} {xs : List Full.Node} {tr : Initial.Derivation}

theorem Setup.at_eq (ready : Setup src s q ctx) (pos : Usize) :
    Head.at ⟨s.log.live, q⟩ pos = ok (child q ctx pos) := by
  simp only [Head.at, ready.hc]
  rfl

theorem Setup.mode (ready : Setup src s q ctx) (ext : full.Extends s t) :
    (ctx.enter .parameterModifiers).mode = specMode t.mode :=
  ready.hm.trans (congrArg specMode ext.1.symm)

theorem recorded_append {rest : Initial.Derivation} (first : recorded s t tr)
    (next : recorded t u rest) : recorded s u (tr.append rest) := by
  simp [recorded, Initial.Derivation.append] at *
  rw [next, first, List.append_assoc]

theorem finish (ready : Setup src s q ctx) (ext : full.Extends s t)
    (ht : recorded s t tr) {v : Initial.Items Full.Node}
    (rel : full.ItemsRel (specSource src) t a v a.span.stop.val)
    (hit : read src q ctx = .hit v a.span.stop.val tr) :
    (do let next ← parameter.after_groups src t ⟨s.log.live, q⟩ (some a); ok (next, t))
      ⦃ next u => Delivers src (q.depth.val + 1) (outcome src s q ctx) next u ⦄ := by
  apply WP.spec_bind (parameter.after_groups_some src s t q ctx a v tr ready.hm ready.hc
    ready.valid ready.wide ready.children ext ht rel hit)
  intro next post
  rw [WP.spec_ok]
  exact post

theorem finish_chunk (ready : Setup src s q ctx) (ext : full.Extends s t)
    (ht : recorded s t tr) (chunk : Chunk (specSource src) t a q.pos.val xs)
    (hit : read src q ctx = Initial.prependReply tr (Full.groupEnd q.pos.val a.span.stop.val xs)) :
    (do let next ← parameter.after_groups src t ⟨s.log.live, q⟩ (some a); ok (next, t))
      ⦃ next u => Delivers src (q.depth.val + 1) (outcome src s q ctx) next u ⦄ := by
  apply finish (tr := tr) ready ext ht chunk.rel
  simpa [Full.groupEnd, Initial.prependReply, Initial.Derivation.append] using hit

theorem parse_words (ready : Setup src s q ctx) (ext : full.Extends s t) (pos : Usize) :
    modifier_list.parse_modifier_list src t (child q ctx pos)
      ⦃ r out => full.ItemsPost (specSource src) t r out
        (Initial.run Full.grammar (specSource src) q.depth.val .modifier_list
          (ctx.enter .parameterModifiers) pos.val) ⦄ :=
  modifier_list.parse_modifier_list_spec _ _ _ _ (ready.mode ext) rfl ext.2.1 ready.wide

end seedbed_typescript.parser.driver.groups
