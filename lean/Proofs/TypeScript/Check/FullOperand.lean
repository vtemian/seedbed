import Proofs.TypeScript.Check.FullOperandScan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.operand

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

open Full.OperandCheck hiding Route route named arrow

private def choose : Full.OperandCheck.Route → Route
  | .function => .Function
  | .klass => .Class
  | .yieldValue => .Yield
  | .satisfies => .Satisfies
  | .arrow => .Arrow
  | .whole => .Whole

private theorem route_eq (tag : Tag) : route tag = ok (choose (Full.OperandCheck.route tag.view)) := by
  cases tag <;> simp only [route, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem block_eq (tag : Tag) : block tag = ok (tag.view == .block) := by
  cases tag <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {env : Full.CheckEnv}

private theorem named_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) {k start : Usize}
    (slot : (n.kind.layout.map Full.Slot.name)[k.val]? = some "name")
    (lo : start.val = n.span.start) :
    named src x h k start ⦃ r => r.map specSpan = Full.OperandCheck.named env n ⦄ := by
  rw [named, Full.OperandCheck.named]
  apply WP.spec_bind (at_spec (k := k) all incoming slot)
  intro got hv
  generalize n.atRole "name" = key at hv ⊢
  cases hv with
  | none =>
    rw [← lo]
    exact token_at_spec src x start env bytes kind
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, good⟩
    exact (WP.spec_ok _).mpr (congrArg some good.span)

private theorem satisfies_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (on : n.kind = .satisfiesExpression) :
    satisfies src x h ⦃ r => r.map specSpan = satisfiesAt env n ⦄ := by
  rw [satisfies, satisfiesAt]
  apply WP.spec_bind (at_spec (k := 0#usize) (role := "expression") all incoming (by rw [on]; rfl))
  intro got hv
  generalize n.atRole "expression" = expr at hv ⊢
  cases hv with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, good⟩
    simp only [Option.bind_eq_bind, Option.bind_some, ← good.span]
    exact token_at_spec src x info.span.stop env bytes kind

private theorem arrow_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (on : n.kind = .arrowFunction)
    {range : text.Span} (spanEq : specSpan range = n.span) :
    arrow src x h range ⦃ r => r.map specSpan = Full.OperandCheck.arrow (specSource src) n ⦄ := by
  rw [arrow, Full.OperandCheck.arrow]
  apply WP.spec_bind (at_spec (k := 5#usize) (role := "body") all incoming (by rw [on]; rfl))
  intro got hv
  generalize n.atRole "body" = body at hv ⊢
  cases hv with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some _ b present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, good⟩
    simp only [block_eq, good.tag, Std.bind_ok, Option.bind_eq_bind, Option.bind_some, bne]
    cases active : b.kind == .block with
    | false => exact (WP.spec_ok _).mpr (congrArg some spanEq)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (at_spec (k := 4#usize) (role := "equalsGreaterThanToken")
        all incoming (by rw [on]; rfl))
      intro marker edge
      generalize n.atRole "equalsGreaterThanToken" = id at edge ⊢
      cases edge with
      | none => exact (WP.spec_ok _).mpr rfl
      | some found =>
        apply WP.spec_bind (all.header found)
        rintro _ ⟨token, rfl, ht⟩
        apply WP.spec_bind (line_end_spec src token.span.stop info.span.stop range.stop)
        intro stop endEq
        apply (WP.spec_ok _).mpr
        simp only [Option.bind_some, Option.map_some, ← ht.span, ← good.span, ← spanEq,
          specSpan, endEq, Option.pure_def]

theorem span_spec (src : Slice U8) (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    span src x h ⦃ r => r.map specSpan = Full.operandSpan env n ⦄ := by
  rw [span, operandSpan_eq]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, good⟩
  have layout := route_layout n.kind
  have lo : info.span.start.val = n.span.start := congrArg Span.start good.span
  simp only [route_eq, good.tag, Std.bind_ok]
  generalize Full.OperandCheck.route n.kind = r at layout ⊢
  cases r <;> simp only [Layout] at layout
  · exact named_spec (k := 2#usize) all incoming bytes kind (by rw [layout]; rfl) lo
  · exact named_spec (k := 1#usize) all incoming bytes kind (by rw [layout]; rfl) lo
  · simpa only [lo] using! token_at_spec src x info.span.start env bytes kind
  · exact satisfies_spec all incoming bytes kind layout
  · rw [Full.OperandCheck.read, bytes]
    exact arrow_spec all incoming layout good.span
  · exact (WP.spec_ok _).mpr (congrArg some good.span)

end seedbed_typescript.check.operand
