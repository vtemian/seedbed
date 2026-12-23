import Proofs.TypeScript.Parser.DriverMemberPath
import Spec.TypeScript.Full.CallEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.member.Path

open Spec.TypeScript

variable {p : Path} {t u : full.Parser}

def parent (p : Path) (stop : Usize) (kind : full.Kind) : full.Node :=
  ⟨⟨p.left.span.start, stop⟩, p.head.inner.context, kind⟩

abbrev build (p : Path) (stop : Usize) (action : Full.Access) : Full.Node :=
  Full.Suffix.apply p.ctx p.value ⟨action, stop.val⟩

def Projects (p : Path) (u : full.Parser) (stop : Usize)
    (action : Full.Access) (kind : full.Kind) : Prop :=
  full.decodeNode p.source (full.decode p.source u.nodes.val) (p.parent stop kind) =
    some (p.build stop action)

theorem Ready.append_spec (h : p.Ready t) (recur : p.Recur) (stop : Usize)
    (action : Full.Access) (kind : full.Kind) (tr : Initial.Derivation)
    (grow : full.Extends t u) (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens)
    (decode : p.Projects u stop action kind) :
    append p.src u p.input stop kind ⦃ next out =>
      p.sends (.hit (.inl ⟨action, stop.val⟩) stop.val tr) next out ⦄ := by
  have span : (p.build stop action).span = specSpan (p.parent stop kind).span := by
    rw [build, Full.Suffix.apply, Full.Suffix.build_span, h.rel.2.1]
    rfl
  have remaining := Full.access_remaining p.enough progress.1 progress.2
  unfold append
  apply WP.spec_bind (push_spec (n := p.parent stop kind) grow.2.1 p.wide decode span)
  rintro ⟨r, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · change (do let s ← failed .TooLarge; ok (s, out)) ⦃ next final =>
      p.sends (.hit (.inl ⟨action, stop.val⟩) stop.val tr) next final ⦄
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    exact ⟨(h.ext.trans grow).trans more, Or.inl size⟩
  have log : out.log.tokens.map specToken =
      p.s.log.tokens.map specToken ++ (p.first.append tr).tokens := by
    simp [same, tokens, h.tokens, Initial.Derivation.append]
  have atStop : stop.val = item.span.stop.val := rel.1
  have next := recur out item _ (p.first.append tr) ((h.ext.trans grow).trans more)
    ⟨rfl, rel.2⟩ log (by rw [← atStop]; exact remaining)
  rw [← atStop] at next
  simp only [sends, output, finish, ite_eq_right (Nat.not_le.mpr progress.1),
    Full.prependReply_append]
  exact next

theorem Ready.parent_bounds (h : p.Ready t) {stop : Usize} {kind : full.Kind}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length) :
    (p.parent stop kind).span.start.val ≤ (p.parent stop kind).span.stop.val ∧
    (p.parent stop kind).span.stop.val ≤ p.source.length :=
  ⟨h.bounds.1.trans progress.1.le, progress.2⟩

theorem Ready.bang_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length) :
    p.Projects u stop .nonNull (.NonNullExpression p.left.id) := by
  have lm := (h.rel.grow grow).2.2
  unfold full.Means at lm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, build, Full.Suffix.apply, Full.Suffix.build, h.rel.2.1]
  rfl

theorem Ready.property_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length)
    {item : full.Parsed} {node : Full.Node}
    (rm : full.Means p.source u item.id node) :
    p.Projects u stop (.property node) (.PropertyAccessExpression p.left.id item.id) := by
  have lm := (h.rel.grow grow).2.2
  unfold full.Means at lm rm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, rm, build, Full.Suffix.apply, Full.Suffix.build, h.rel.2.1]
  rfl

theorem Ready.element_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length)
    {item : full.Parsed} {node : Full.Node}
    (rm : full.Means p.source u item.id node) :
    p.Projects u stop (.element node) (.ElementAccessExpression p.left.id item.id) := by
  have lm := (h.rel.grow grow).2.2
  unfold full.Means at lm rm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, rm, build, Full.Suffix.apply, Full.Suffix.build, h.rel.2.1]
  rfl

theorem Ready.tagged_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length)
    {item : full.Parsed} {node : Full.Node}
    (rm : full.Means p.source u item.id node) :
    p.Projects u stop (.tagged node) (.TaggedTemplateExpression p.left.id item.id) := by
  have lm := (h.rel.grow grow).2.2
  have target := lm.callTarget
  unfold full.Means at lm rm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, rm, target, build, Full.Suffix.apply, Full.Suffix.build, h.rel.2.1]
  rfl

theorem Ready.call_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length)
    {items : full.Items} {args : Initial.Items Full.Node}
    (rm : full.resolveItems p.source (full.decode p.source u.nodes.val) items = some args) :
    p.Projects u stop (.call args) (.CallExpression p.left.id items) := by
  have lm := (h.rel.grow grow).2.2
  have target := lm.callTarget
  unfold full.Means at lm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, rm, target, build, Full.Suffix.apply, Full.Suffix.build, h.rel.2.1]
  rfl

end seedbed_typescript.parser.driver.member.Path
