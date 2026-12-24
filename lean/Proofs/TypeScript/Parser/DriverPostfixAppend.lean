import Proofs.TypeScript.Parser.DriverPostfixPath
import Spec.TypeScript.Full.AccessRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_postfix.Path

open Spec.TypeScript

variable {p : Path} {t u : full.Parser}

def parent (p : Path) (stop : Usize) (kind : full.Kind) : full.Node :=
  ⟨⟨p.left.span.start, stop⟩, p.head.inner.context, kind⟩

def Projects (p : Path) (u : full.Parser) (stop : Usize)
    (action : Full.TypeSuffix) (kind : full.Kind) : Prop :=
  full.decodeNode p.source (full.decode p.source u.nodes.val) (p.parent stop kind) =
    some (action.build p.ctx p.value)

theorem Ready.append_spec (h : p.Ready t) (recur : p.Recur) (stop : Usize)
    (action : Full.TypeSuffix) (kind : full.Kind) (tr : Initial.Derivation)
    (grow : full.Extends t u) (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length)
    (ending : action.stop = stop.val)
    (tokens : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens)
    (decode : p.Projects u stop action kind) :
    p.advance (append u p.input stop kind) ⦃ next out =>
      p.sends (.hit action stop.val tr) next out ⦄ := by
  have span : (action.build p.ctx p.value).span = specSpan (p.parent stop kind).span := by
    rw [Full.TypeSuffix.build_span, h.rel.2.1, ending]
    rfl
  have remaining := Full.access_remaining p.enough progress.1 progress.2
  unfold advance append
  apply WP.spec_bind (push_spec (n := p.parent stop kind) grow.2.1 p.wide decode span)
  rintro ⟨r, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    exact ⟨(h.ext.trans grow).trans more, Or.inl size⟩
  have log : out.log.tokens.map specToken =
      p.s.log.tokens.map specToken ++ (p.first.append tr).tokens := by
    simp [same, tokens, h.tokens, Initial.Derivation.append]
  have atStop : stop.val = item.span.stop.val := rel.1
  have next := recur out item _ (p.first.append tr) ((h.ext.trans grow).trans more)
    (driver.cursor.Read.Valid.node ⟨rfl, rel.2⟩
      (h.parsed.lo.trans (h.parsed.gap.trans (progress.1.le.trans atStop.le))))
    log (by rw [← atStop]; exact remaining)
  rw [← atStop] at next
  simp only [sends, output, finish, ite_eq_right (Nat.not_le.mpr progress.1),
    Full.prependReply_append]
  exact next

theorem Ready.parent_bounds (h : p.Ready t) {stop : Usize} {kind : full.Kind}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length) :
    (p.parent stop kind).span.start.val ≤ (p.parent stop kind).span.stop.val ∧
    (p.parent stop kind).span.stop.val ≤ p.source.bytes.length :=
  ⟨h.bounds.1.trans progress.1.le, progress.2⟩

theorem Ready.nullable_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length) :
    p.Projects u stop (.nullable stop.val) (.JsDocNullableType p.left.id true) := by
  have lm := (h.rel.grow grow).2.2
  unfold full.Means at lm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, Full.TypeSuffix.build, h.rel.2.1]
  rfl

theorem Ready.nonNullable_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length) :
    p.Projects u stop (.nonNullable stop.val) (.JsDocNonNullableType p.left.id true) := by
  have lm := (h.rel.grow grow).2.2
  unfold full.Means at lm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, Full.TypeSuffix.build, h.rel.2.1]
  rfl

theorem Ready.array_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length) :
    p.Projects u stop (.bracket ⟨none, stop.val⟩) (.ArrayType p.left.id) := by
  have lm := (h.rel.grow grow).2.2
  unfold full.Means at lm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, Full.TypeSuffix.build, Full.TypeBracket.build, h.rel.2.1]
  rfl

theorem Ready.index_projects (h : p.Ready t) (grow : full.Extends t u) {stop : Usize}
    (progress : p.cursor < stop.val ∧ stop.val ≤ p.source.length)
    {item : full.Parsed} {node : Full.Node}
    (rm : full.Means p.source u item.id node) :
    p.Projects u stop (.bracket ⟨some node, stop.val⟩) (.IndexedAccessType p.left.id item.id) := by
  have lm := (h.rel.grow grow).2.2
  unfold full.Means at lm rm
  rw [Projects, full.decodeNode, ite_eq_left (h.parent_bounds progress)]
  simp only [parent, p.context, lm, rm, Full.TypeSuffix.build, Full.TypeBracket.build, h.rel.2.1]
  rfl

end seedbed_typescript.parser.driver.type_postfix.Path
