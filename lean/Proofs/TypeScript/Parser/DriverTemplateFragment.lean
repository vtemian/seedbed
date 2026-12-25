import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.DriverTemplateFlavor
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.template

open Spec.TypeScript

private def joined (f : Flavor) (ctx : Initial.Context) (p l : full.Parsed) : full.Node :=
  ⟨⟨p.span.start, l.span.stop⟩, full.project ctx, match f with
    | .Ordinary | .Tagged => .TemplateSpan p.id l.id
    | .«Type» => .TemplateLiteralTypeSpan p.id l.id⟩

private theorem publish_span {src : Source} {s : full.Parser} {p l : full.Parsed}
    {value lit : Full.Node} {stop : Nat} (f : Flavor) (ctx : Initial.Context)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (child : full.NodeRel src s p value p.span.stop.val)
    (literal : full.NodeRel src s l lit stop) (lo : p.span.stop.val ≤ stop) :
    publish s (joined f ctx p l) ⦃ next out =>
      Published src s (Full.Node.templateSpan f.target ctx value lit) stop next out ⦄ := by
  obtain ⟨_, hp, vp⟩ := child
  obtain ⟨rfl, hl, vl⟩ := literal
  have lower := vp.bounds.1
  have upper := vl.bounds.2
  rw [hp] at lower
  rw [hl] at upper
  have bounds : (joined f ctx p l).span.start.val ≤ (joined f ctx p l).span.stop.val ∧
      (joined f ctx p l).span.stop.val ≤ src.length := ⟨lower.trans lo, upper⟩
  refine driver.publish_spec h h32 ?_ ?_
  · unfold full.Means at vp vl
    rw [full.decodeNode, ite_eq_left bounds]
    cases f <;> simp only [joined, vp, vl, Flavor.target, Full.Node.templateSpan, hp, hl] <;> rfl
  · cases f <;> simp only [Flavor.target, Full.Node.templateSpan, hp, hl] <;> rfl

def recordFragment (t : full.Parser) (f : Flavor) (ctx : Initial.Context)
    (p : full.Parsed) (x : token.Token) (k : full.Kind) : Result (Step × full.Parser) := do
  let (r, u) ← primary.record t (full.project ctx) x k
  match r with
  | .Ok l => publish u (joined f ctx p l)
  | .Err e => do
    let next ← failed e
    ok (next, u)

theorem recordFragment_spec {src : reader.Input} [src.Fresh] {s t : full.Parser} {f : Flavor} {ctx : Initial.Context}
    {p : full.Parsed} {x : token.Token} {k : full.Kind} {depth : Nat} {value lit : Full.Node}
    {first : Initial.Derivation} {marks : List Initial.Mark}
    (h32 : U32.max < Usize.max) (ext : full.Extends s t)
    (rel : full.NodeRel src.spec t p value p.span.stop.val)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed)
    (lo : p.span.stop.val ≤ x.span.stop.val)
    (hd : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
      ⟨x.span, full.project ctx, k⟩ = some lit) (hs : lit.span = specSpan x.span)
    (quiet : Initial.Derivation.observed ⟨[specToken x], marks⟩ =
      Full.HintReport.atom (specToken x) := by rfl) :
    recordFragment t f ctx p x k ⦃ next u => Delivers src depth (nodePost src s
      (Initial.prependReply first (.hit (Full.Node.templateSpan f.target ctx value lit)
        x.span.stop.val ⟨[specToken x], marks⟩))) next u ⦄ := by
  unfold recordFragment
  apply WP.spec_bind (primary.record_spec (x := x) (marks := marks) ext.2.1 h32 hd hs quiet)
  rintro ⟨r, u⟩ ⟨more, result⟩
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    change ok (Step.Done (.Err (.Parse e)), u) ⦃ next out => _ ⦄
    rw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => cases result.2
    case TooLarge => exact result
    all_goals cases result
  | Ok l =>
    obtain ⟨v, q, tr, hit, literal, ht⟩ := result
    cases hit
    apply WP.spec_mono (publish_span f ctx more.2.1 h32 (rel.grow more) literal lo)
    rintro ⟨next, out⟩ ⟨last, log, (⟨rfl, size⟩ | ⟨item, rfl, answer⟩)⟩
    · apply Delivers.done
      exact ⟨grow.trans last, Or.inl size⟩
    · apply Delivers.done
      refine ⟨grow.trans last, _, _, _, rfl, ⟨item, rfl, answer⟩, ?_⟩
      simp [log, ht, tokens]

end seedbed_typescript.parser.driver.template
