import Proofs.TypeScript.Parser.DriverModuleStatement
import Proofs.TypeScript.Parser.DriverParenPublish
import Spec.TypeScript.Full.ModuleSourceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.module_source

open Spec.TypeScript

open module_statement

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {pos : Usize} {first : Initial.Derivation} {source : module_source.Source} {v : Full.Node}
  {owner : Full.SourceOwner}

inductive Owner.Valid (src : Spec.TypeScript.Source) (s : full.Parser) :
    Owner → Full.SourceOwner → Prop where
  | importing {key clause}
      (h : full.resolveOptional (full.decode src s.nodes.val) key = some clause) :
      Owner.Valid src s (.Import key) (.importing clause)
  | exporting {typed key clause}
      (h : full.resolveOptional (full.decode src s.nodes.val) key = some clause) :
      Owner.Valid src s (.Export typed key) (.exporting typed clause)

theorem Owner.Valid.grow {r : Spec.TypeScript.Source} {o : Owner}
    (valid : Owner.Valid r t o owner) (ext : full.Extends t u) : Owner.Valid r u o owner := by
  cases valid with
  | importing h => exact .importing (arrow.optional_grow h ext.2.2.1)
  | exporting h => exact .exporting (arrow.optional_grow h ext.2.2.1)

theorem Owner.Valid.exported_eq {r : Spec.TypeScript.Source} {o : Owner}
    (valid : Owner.Valid r t o owner) : exported o = ok owner.exported := by
  cases valid <;> rfl

theorem local_spec (h : Ready src s t head.lead ctx pos first)
    (valid : Owner.Valid (specSource src) t head.owner owner) :
    «local» src t head pos ⦃ next u => delivers src s head.lead.q (Initial.prependReply first
      (Full.moduleLocal (specSource src) ctx head.lead.start.val pos.val head.lead.q.depth.val
        owner)) next u ⦄ := by
  rw [«local»]
  cases head with
  | mk lead o =>
    change Owner.Valid _ _ o owner at valid
    cases valid with
    | importing =>
      rw [h.saved]
      exact rollback_spec h.log h.ext
    | @exporting typed id clause resolved =>
      rw [Full.moduleLocal]
      apply module_statement.finish_spec h true (build := fun stop =>
        Full.Node.reExport ctx ⟨lead.start.val, stop⟩ typed clause none)
      intro u endPos ext lo hi
      refine ⟨?_, rfl⟩
      rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
      simp only [arrow.optional_grow (t := u) resolved ext.2.2.1]
      rfl

private theorem complete_import (start : Usize)
    {id : full.NodeId} {attrs clause : Option Full.Node} {key names : Option full.NodeId}
    (hc : full.resolveOptional (full.decode (specSource src) t.nodes.val) names = some clause)
    (hs : full.Means (specSource src) t id v)
    (ha : full.resolveOptional (full.decode (specSource src) t.nodes.val) key = some attrs) :
    Projects (specSource src) t ctx start (.ImportDeclaration names id key)
      (Full.SourceOwner.build ctx start.val (.importing clause) v attrs) := by
  intro u stop ext lo hi
  have child := hs.grow ext.2.2.1
  unfold full.Means at child
  refine ⟨?_, rfl⟩
  rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
  simp only [arrow.optional_grow (t := u) hc ext.2.2.1, child,
    arrow.optional_grow (t := u) ha ext.2.2.1]
  rfl

theorem complete_spec (h : Ready src s t source.head.lead ctx pos first)
    (valid : Owner.Valid (specSource src) t source.head.owner owner)
    (hs : full.Means (specSource src) t source.node v)
    {attrs : Option Full.Node} {key : Option full.NodeId}
    (ha : full.resolveOptional (full.decode (specSource src) t.nodes.val) key = some attrs) :
    complete src t source key pos ⦃ next u => delivers src s source.head.lead.q
      (Initial.prependReply first (Full.moduleFinish (specSource src)
        (Full.moduleScope ctx owner.exported) pos.val source.head.lead.q.depth.val
        (Full.SourceOwner.build ctx source.head.lead.start.val owner v attrs))) next u ⦄ := by
  rw [complete]
  obtain ⟨⟨lead, o⟩, id, _⟩ := source
  change Owner.Valid _ _ o owner at valid
  cases valid with
  | @importing names clause hc =>
    simp only [Std.bind_ok]
    change (do let b ← exported (.Import names)
               module_statement.finish src t (lead, b) (.ImportDeclaration names id key) pos) ⦃ _ => _ ⦄
    rw [exported, Std.bind_ok]
    exact module_statement.finish_spec h false (complete_import lead.start hc hs ha)
  | @exporting typed names clause hc =>
    simp only [Std.bind_ok]
    change (do let b ← exported (.Export typed names)
               module_statement.finish src t (lead, b) (.ExportDeclaration typed names (some id) key) pos) ⦃ _ => _ ⦄
    rw [exported, Std.bind_ok]
    apply module_statement.finish_spec h true (kind := .ExportDeclaration typed names (some id) key)
      (build := Full.SourceOwner.build ctx lead.start.val
      (.exporting typed clause) v attrs)
    intro u stop ext lo hi
    have resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some id) = some (some v) := Option.map_eq_some_iff.mpr ⟨_, hs.grow ext.2.2.1, rfl⟩
    refine ⟨?_, rfl⟩
    rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
    simp only [arrow.optional_grow (t := u) hc ext.2.2.1, resolved,
      arrow.optional_grow (t := u) ha ext.2.2.1]
    rfl

end seedbed_typescript.parser.driver.module_source
