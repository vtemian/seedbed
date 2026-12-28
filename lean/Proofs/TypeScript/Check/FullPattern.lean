import Proofs.TypeScript.Check.FullVariableList
import Proofs.TypeScript.Check.FullBindingOwner
import Proofs.TypeScript.Check.FullChoiceReceiverCheckBody
import Proofs.TypeScript.Check.FullWrite
import Proofs.TypeScript.Check.FullFlowWord
import Spec.TypeScript.Full.CheckPatternRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.pattern

open Spec.TypeScript
open parser.full check_stack check_view source_file

def RestHits.view (hits : RestHits) : Full.PatternCheck.Rest :=
  ⟨hits.last.map specSpan, hits.comma.map specSpan, hits.renamed.map specSpan,
    hits.initializer.map specSpan⟩

def SpreadHits.view (hits : SpreadHits) : Full.PatternCheck.Spread :=
  ⟨hits.last_array.map specSpan, hits.last_object.map specSpan, hits.initializer.map specSpan,
    hits.nested.map specSpan, hits.target.map specSpan, hits.optional.map specSpan⟩

def Position.view (place : Position) : Bool × Option Span :=
  (place.last, place.comma.map specSpan)

def Spread.view : pattern.Spread → Full.PatternCheck.Route
  | .Array => .array
  | .Object => .object
  | .Other => .other

private theorem route_spec (t : Tag) :
    spread t ⦃ r => r.view = Full.PatternCheck.route t.view ⦄ := by
  cases t <;> simp only [spread, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

private theorem spreads_eq (t : Tag) : spreads t = ok (Full.PatternCheck.spreads t.view) := by
  cases t <;> rfl

private theorem grouped_eq (t : Tag) : grouped t = ok (t.view == .parenthesizedExpression) := by
  cases t <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node} {s : Stack}
    {fs : List Full.CheckCursor.Frame}

private theorem rest_name_spec (all : Complete src x) (node : At src x h n) {t : Tag}
    (tag : t.view = n.kind) :
    rest_name x h t ⦃ r => roles.Viewed r (Full.PatternCheck.name n) ⦄ := by
  rw [rest_name, parameter_check.element_eq, tag, Std.bind_ok, Full.PatternCheck.name]
  cases n.kind == .bindingElement with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (signatures.has_spec (key := 3#usize) (role := "dotDotDotToken") all node rfl)
    rintro _ rfl
    cases n.hasRole "dotDotDotToken" with
    | false => exact (WP.spec_ok _).mpr .none
    | true => exact roles.read_spec (key := 4#usize) (role := "name") all node rfl

private theorem eligible_spec (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) {t outer : Tag} (tag : t.view = n.kind)
    (owner : Full.Node) (outside : outer.view = owner.kind) :
    eligible x h s t outer ⦃ r => r =
      Full.PatternCheck.eligible n owner ((Full.CheckCursor.path fs).drop 1) ⦄ := by
  rw [eligible, Full.PatternCheck.eligible, write.literal_eq, outside, Std.bind_ok]
  cases owner.kind.literalPattern with
  | true =>
    simp only [↓reduceIte, spreads_eq, tag, Std.bind_ok]
    cases Full.PatternCheck.spreads n.kind with
    | false => exact (WP.spec_ok _).mpr rfl
    | true => exact write.path.assigned_from all path 1#usize
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, parameter_check.pattern_eq, outside, Std.bind_ok]
    cases owner.kind.bindingPattern with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (rest_name_spec all node tag)
      intro got found
      generalize Full.PatternCheck.name n = value at found ⊢
      cases found <;> exact (WP.spec_ok _).mpr rfl

private theorem located_spec (all : Complete src x) (node : At src x h n)
    (span : text.Span) (role : String) (position : n.kind.layout[0]? = some (.many role))
    {xs : Initial.Items Full.Node} (items : n.itemsAt role = some xs) :
    located x h span ⦃ r => r.map Position.view =
      Full.PatternCheck.located (specSpan span) xs ⦄ := by
  rw [located, Full.PatternCheck.located]
  apply WP.spec_bind (many_spec (k := 0#usize) all node position)
  rintro _ ⟨m, ys, rfl, eq, children, shape, count, comma⟩
  rw [items] at eq
  cases eq
  rw [children] at count
  dsimp only
  split
  next positive =>
    step as ⟨i, hi⟩
    have named : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some role := by
      rw [List.getElem?_map, show (0#usize).val = 0 from rfl, position]
      rfl
    have child := children_spec all node named i
    rw [children, show i.val = xs.values.length - 1 by scalar_tac, ← List.getLast?_eq_getElem?] at child
    apply WP.spec_bind child
    intro got found
    generalize xs.values.getLast? = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      apply WP.spec_bind (receiver_check.placed_spec info.span span)
      rintro _ rfl
      apply WP.spec_bind (variable_list.trailing_spec shape comma)
      intro tail same
      rw [hdr.span]
      exact (WP.spec_ok _).mpr (congrArg (fun c => some (_, c)) same)
  next none_ =>
    have empty : xs.values = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    rw [empty]
    exact (WP.spec_ok _).mpr rfl

private theorem position_body (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) {info : Header} (hdr : HeaderRel info n) :
    (do
      let first ← s.ancestor 0#usize
      match first with
      | none => ok none
      | some frame =>
        let parent ← header x frame.parent
        match parent with
        | none => ok none
        | some outer =>
          let on ← eligible x h s info.tag outer.tag
          if on then located x frame.parent info.span else ok none) ⦃ r => r.map Position.view =
      Full.PatternCheck.position n (Full.CheckCursor.path fs) ⦄ := by
  have within (owner : Full.Node) {outer : Tag} (tag : outer.view = owner.kind) :=
    eligible_spec all node path hdr.tag owner tag
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got hv
  generalize Full.CheckCursor.path fs = xs at hv within ⊢
  cases xs with
  | nil =>
    cases hv
    exact (WP.spec_ok _).mpr rfl
  | cons a rest =>
    obtain ⟨owner, role⟩ := a
    cases hv with
    | some present _ =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨outer, rfl, seen⟩
      rw [Full.PatternCheck.position]
      apply WP.spec_bind (within owner seen.tag)
      intro on eq
      rw [List.drop_succ_cons, List.drop_zero] at eq
      rw [← eq]
      cases on with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        have shaped : (owner.kind.literalPattern || owner.kind.bindingPattern) = true := by
          rw [Full.PatternCheck.eligible] at eq
          cases lit : owner.kind.literalPattern with
          | true => rfl
          | false =>
            rw [lit] at eq
            exact (Bool.and_eq_true_iff.mp eq.symm).1
        obtain ⟨label, slot, same⟩ := Full.PatternCheck.members owner shaped
        obtain ⟨xs, hit, _⟩ := Full.CheckView.many_at slot
        dsimp only
        rw [same, hit, ← hdr.span]
        exact located_spec all present info.span label slot hit

private theorem position_spec (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) {info : Header} (hdr : HeaderRel info n) :
    position x h s info ⦃ r => r.map Position.view =
      Full.PatternCheck.position n (Full.CheckCursor.path fs) ⦄ := by
  rw [position, parameter_check.element_eq, hdr.tag, Std.bind_ok]
  cases elem : n.kind == .bindingElement with
  | true => exact position_body all node path hdr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spreads_eq, hdr.tag, Std.bind_ok]
    cases many : Full.PatternCheck.spreads n.kind with
    | true => exact position_body all node path hdr
    | false =>
      apply (WP.spec_ok _).mpr
      cases Full.CheckCursor.path fs with
      | nil => rfl
      | cons a rest =>
        rw [Full.PatternCheck.position, Full.PatternCheck.eligible, Full.PatternCheck.name, elem, many]
        cases a.parent.kind.literalPattern <;> cases a.parent.kind.bindingPattern <;> rfl

private theorem comma_eq (place : Option Position) :
    comma place ⦃ r => r.map specSpan =
      Full.PatternCheck.comma (place.map Position.view) ⦄ := by
  rcases place with _ | ⟨_ | _, tail⟩ <;> exact (WP.spec_ok _).mpr rfl

private theorem early_eq (place : Option Position) (span : text.Span) :
    early place span ⦃ r => r.map specSpan =
      Full.PatternCheck.early (place.map Position.view) (specSpan span) ⦄ := by
  rcases place with _ | ⟨_ | _, tail⟩ <;> exact (WP.spec_ok _).mpr rfl

private theorem present_eq (on : Bool) (span : text.Span) :
    present on span ⦃ r => r.map specSpan =
      Full.PatternCheck.presented on (specSpan span) ⦄ := by
  cases on <;> exact (WP.spec_ok _).mpr rfl

theorem check_rest_pattern_using (bytes : Slice U8)
    (all : Complete (specSource bytes) x) (seen : At (specSource bytes) x h n)
    {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource bytes) x).Path s fs)
    (env : Full.CheckEnv) (source : env.src = specSource bytes)
    (kind : x.source_kind.spec = env.kind) :
    check_rest_pattern bytes x h info s ⦃ r =>
      r.view = Full.PatternCheck.restRuns env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_rest_pattern, Full.PatternCheck.rest_eq, Full.PatternCheck.rest]
  apply WP.spec_bind (position_spec all seen path hdr)
  intro place eq
  dsimp only
  rw [← eq]
  apply WP.spec_bind (comma_eq place)
  intro tail first
  rw [← first]
  apply WP.spec_bind (rest_name_spec all seen hdr.tag)
  intro got found
  generalize Full.PatternCheck.name n = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key word good =>
    dsimp only
    rw [← good.span]
    apply WP.spec_bind (early_eq place key.span)
    intro last second
    rw [← second]
    apply WP.spec_bind (signatures.has_spec (key := 46#usize) (role := "propertyName") all seen rfl)
    rintro _ rfl
    apply WP.spec_bind (present_eq (n.hasRole "propertyName") key.span)
    intro other third
    rw [← third]
    apply WP.spec_bind (signatures.has_spec (key := 7#usize) (role := "initializer") all seen rfl)
    rintro _ rfl
    cases n.hasRole "initializer" with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (flow.word_spec bytes x key.span.stop .Equal env source kind)
      intro hit last
      change hit.map specSpan = Full.AbruptCheck.word env (specSpan key.span).stop .equal at last
      simp only [↓reduceIte]
      rw [← last]
      exact (WP.spec_ok _).mpr rfl

private theorem destructures_loop_spec {h : Handle} {n : Full.Node} (all : Complete src x)
    (node : At src x h n) :
    destructures_loop h x ⦃ r => r = n.withoutParens.kind.literalPattern ⦄ := by
  rw [destructures_loop.eq_def]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [grouped_eq, hdr.tag, Std.bind_ok]
  by_cases on : n.kind = .parenthesizedExpression
  · rw [beq_iff_eq.mpr on]
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
    intro inner rel
    obtain ⟨m, hm, eq, lt⟩ := Full.PatternCheck.parens n on
    rw [hm] at rel
    rw [eq]
    cases rel with
    | some child => exact destructures_loop_spec all child
  · rw [beq_eq_false_iff_ne.mpr on, Full.PatternCheck.bare n on]
    simp only [Bool.false_eq_true, ↓reduceIte, write.literal_eq, hdr.tag]
    exact (WP.spec_ok _).mpr rfl
termination_by sizeOf n
decreasing_by exact lt

private theorem default_value_spec (all : Complete src x) (node : At src x h n) :
    default_value x h ⦃ r => r.map specSpan = Full.PatternCheck.defaultValue n ⦄ := by
  rw [default_value, Full.PatternCheck.defaultValue]
  apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
  intro got found
  generalize n.atRole "expression" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key expr present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (write.simple_spec all present hdr.tag)
    rintro _ rfl
    rw [Option.bind_some]
    cases expr.simpleAssignment with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (roles.read_spec (key := 101#usize) (role := "operatorToken") all present rfl)
      intro op rel
      simp only [↓reduceIte]
      generalize expr.atRole "operatorToken" = answer at rel ⊢
      cases rel with
      | none => exact (WP.spec_ok _).mpr rfl
      | some good => exact (WP.spec_ok _).mpr (congrArg some good.span)

private theorem array_spec (all : Complete src x) (node : At src x h n) {info : Header}
    (hdr : HeaderRel info n) (last : Bool) :
    array x h info last ⦃ r => r.view = Full.PatternCheck.array n last ⦄ := by
  rw [array, Full.PatternCheck.array]
  cases last with
  | false =>
    rw [← hdr.span]
    simp only [empty, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (default_value_spec all node)
    intro got eq
    rw [← eq]
    simp only [empty, Std.bind_ok]
    exact (WP.spec_ok _).mpr rfl

private theorem object_spec (bytes : Slice U8) (all : Complete (specSource bytes) x)
    (node : At (specSource bytes) x h n) (env : Full.CheckEnv)
    (source : env.src = specSource bytes) (kind : x.source_kind.spec = env.kind)
    (last : Option text.Span) :
    object bytes x h last ⦃ r => r.view =
      Full.PatternCheck.object env n (last.map specSpan) ⦄ := by
  rw [object, Full.PatternCheck.object]
  apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
  intro got found
  generalize n.atRole "expression" = value at found ⊢
  cases found with
  | none =>
    simp only [empty, Std.bind_ok]
    exact (WP.spec_ok _).mpr rfl
  | @some key expr present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    dsimp only
    apply WP.spec_bind (destructures_loop_spec all present)
    rintro _ rfl
    cases expr.withoutParens.kind.literalPattern with
    | true =>
      rw [← hdr.span]
      simp only [empty, ↓reduceIte, Std.bind_ok]
      exact (WP.spec_ok _).mpr rfl
    | false =>
      apply WP.spec_bind (write.simple_spec all present hdr.tag)
      rintro _ rfl
      cases expr.simpleAssignment with
      | true =>
        simp only [empty, ↓reduceIte, Std.bind_ok]
        exact (WP.spec_ok _).mpr rfl
      | false =>
        apply WP.spec_bind (reference.check_spec bytes all present env source kind)
        intro slots rel
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← rel.first, ← rel.second]
        simp only [empty, Std.bind_ok]
        exact (WP.spec_ok _).mpr rfl

theorem check_spread_pattern_using (bytes : Slice U8)
    (all : Complete (specSource bytes) x) (seen : At (specSource bytes) x h n)
    {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource bytes) x).Path s fs)
    (env : Full.CheckEnv) (source : env.src = specSource bytes)
    (kind : x.source_kind.spec = env.kind) :
    check_spread_pattern bytes x h info s ⦃ r =>
      r.view = Full.PatternCheck.spreadRuns env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_spread_pattern, Full.PatternCheck.spread_eq, Full.PatternCheck.spread]
  apply WP.spec_bind (position_spec all seen path hdr)
  intro place eq
  dsimp only
  rw [← eq]
  cases place with
  | none => exact (WP.spec_ok _).mpr rfl
  | some spot =>
    obtain ⟨last, tail⟩ := spot
    apply WP.spec_bind (route_spec info.tag)
    intro way route
    rw [hdr.tag] at route
    simp only [Option.map_some, Position.view]
    rw [← route]
    cases way with
    | Array => exact array_spec all seen hdr last
    | Other => exact (WP.spec_ok _).mpr rfl
    | Object =>
      apply WP.spec_bind (present_eq (!last) info.span)
      intro early same
      simp only [Spread.view, Full.PatternCheck.evaluate]
      rw [← hdr.span, ← same]
      exact object_spec bytes all seen env source kind early

end seedbed_typescript.check.pattern
