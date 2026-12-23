import Proofs.TypeScript.Parser.DriverGroupsStart
import Proofs.TypeScript.Parser.DriverListComma
import Proofs.TypeScript.Parser.DriverNodeRun
import Proofs.TypeScript.Parser.DriverProbeClose
import Spec.TypeScript.Full.ProbeParameterContinue
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.parameter_probe

open Spec.TypeScript
open list (Head)

abbrev runAt (src : Slice U8) (head : Head) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) head.depth.val

abbrev read (src : Slice U8) (head : Head) (ctx : Initial.Context) :=
  Full.probeParameterRead (specSource src) head.depth.val Full.driverRules ctx head.items.span.stop.val

abbrev Goal (src : Slice U8) (head : Head) (post : Post) :=
  Delivers src (head.depth.val + 1) post

structure Loop (src : Slice U8) (s : full.Parser) (head : Head) (ctx : Initial.Context)
    (items : Initial.Items Full.Node) (post : Post) : Prop where
  hm : ctx.mode = specMode s.mode
  hc : head.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src head.depth.val
  data : head.Valid (specSource src) s items
  onMiss : ∀ {t : full.Parser}, full.Extends s t → t.log.tokens = s.log.tokens →
    read src head ctx = .fail .miss →
    close src t head ⦃ k u => Goal src head post k u ⦄
  onError : ∀ {t : full.Parser} {e : error.ParseError}, full.Extends s t → e ≠ .Miss →
    full.FailurePost s t e (read src head ctx) →
    Goal src head post (.Done (.Err (.Parse e))) t
  onPending : ∀ {t : full.Parser} {target : rule.Rule}, full.Extends s t →
    read src head ctx = .fail (.pending (rule.decode target)) →
    pending t head.saved target ⦃ k u => Goal src head post k u ⦄
  onHit : ∀ {t : full.Parser} {after : Head} {entry : Full.ProbeEntry} {stop : Nat}
      {tr : Initial.Derivation}, full.Extends s t → groups.recorded s t tr →
    read src head ctx = .hit entry stop tr →
    list.CommaRel (specSource src) head t after (Full.pushProbeParameter items entry stop) stop →
    (do let k ← next after; ok (k, t)) ⦃ k u => Goal src head post k u ⦄

variable {src : Slice U8} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
  {items : Initial.Items Full.Node} {post : Post} {tr : Initial.Derivation}

theorem Loop.mode (l : Loop src s head ctx items post) (ext : full.Extends s t) :
    ctx.mode = specMode t.mode :=
  l.hm.trans (congrArg specMode ext.1.symm)

theorem Loop.large (l : Loop src s head ctx items post) (ext : full.Extends s t)
    (max : t.log.live.val = Usize.max) : Goal src head post (.Done (.Err (.Parse .TooLarge))) t :=
  l.onError ext (by intro bad; cases bad) (Or.inr (max ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1)))

theorem Loop.skip (l : Loop src s head ctx items post) {comma : Option Token}
    (ext : full.Extends s t) (ht : groups.recorded s t tr) (pos : Usize)
    (hit : read src head ctx = .hit (none, comma) pos.val tr) :
    (do let k ← parameter_probe.skip head pos comma.isSome; ok (k, t))
      ⦃ k u => Goal src head post k u ⦄ := by
  let after := { head with items := { head.items with
    span := { head.items.span with stop := pos }, trailing_comma := comma.isSome } }
  apply l.onHit (after := after) ext ht hit
  have valid := l.data.grow ext
  have more := Full.probeParameterRead_progress valid.rel.bounds.2 hit
  have lo : head.items.span.start.val ≤ pos.val := valid.rel.bounds.1.trans more.1.le
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have ids : full.Resolved (specSource src) t after.items.values.val items.values := valid.ids
  refine ⟨?_, ?_, valid.size.trans more.1.le, valid.lo⟩
  · simp only [Full.pushProbeParameter, Option.toList, List.append_nil, valid.rel.span]
    exact ids.toItems (items := after.items) lo more.2
  · simp only [Full.pushProbeParameter, Option.toList, List.append_nil]
    exact ids

end seedbed_typescript.parser.driver.parameter_probe
