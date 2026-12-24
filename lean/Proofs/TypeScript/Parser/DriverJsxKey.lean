import Proofs.TypeScript.Parser.DriverJsxInspect
import Proofs.TypeScript.Check.Spelling
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsx_key

open Spec.TypeScript

private def BaseKind (self : Bool) : Full.Kind := if self then .thisKeyword else .identifier
private def JoinKind (ns : Bool) : Full.Kind := if ns then .jsxNamespacedName else .propertyAccessExpression

private def Bounded (src : Source) (sp : text.Span) : Prop :=
  sp.start.val ≤ sp.stop.val ∧ sp.stop.val ≤ src.length

private def PartGood (src : Source) (s : full.Parser) (id : full.NodeId) («name» : Full.Node) :
    Part → Prop
  | .Base self span =>
    Bounded src span ∧ «name».jsxSegments src = [(BaseKind self, (specSpan span).bytes src)]
  | .Step ns left span =>
    Bounded src span ∧ left.val < id.val ∧
    ∃ base, full.Means src s left base ∧ Full.JsxName base ∧
      «name».jsxSegments src = (JoinKind ns, []) ::
        (base.jsxSegments src ++ [(.identifier, (specSpan span).bytes src)])

variable {src : Source} {s : full.Parser} {id : full.NodeId} {«name» : Full.Node}

private theorem part_join {ctx : Initial.Context} {span r : Span} {base : Full.Node}
    (ns : Bool)
    (h : full.Means src s id
      (if ns then .inContext ctx span .jsxNamespacedName (.child base
        (.child (.inContext ctx r .identifier (.derived .nil)) .nil))
       else .inContext ctx span .propertyAccessExpression
         (.child base (.optional none (.child (.inContext ctx r .identifier (.derived .nil)) .nil))))) :
    ∃ left last, part s id = ok (some (.Step ns left last)) ∧ Bounded src last ∧
      left.val < id.val ∧ full.Means src s left base ∧ specSpan last = r := by
  obtain ⟨node, left, right, found, kind, before, head, last⟩ := part_node h
  obtain ⟨item, get, ident, eq⟩ := ident_node last
  refine ⟨left, item.span, ?_, ?_, before, head, eq.symm⟩
  · cases ns <;> simp [part, found, kind, suffix, get, ident]
  · have hb := last.bounds
    change r.start ≤ r.stop ∧ r.stop ≤ src.length at hb
    rw [eq] at hb
    exact hb

private theorem part_spec (h : full.Means src s id «name») (shape : Full.JsxName «name») :
    ∃ p, part s id = ok (some p) ∧ PartGood src s id «name» p := by
  cases shape with
  | ident ctx span =>
    obtain ⟨n, found, kind, eq⟩ := ident_node h
    refine ⟨.Base false n.span, by simp [part, found, kind], ?_, ?_⟩
    · rw [eq] at h; exact h.bounds
    · rw [eq]; exact Full.Node.jsxSegments_identifier ..
  | self ctx span =>
    obtain ⟨n, found, kind, eq⟩ := self_node h
    refine ⟨.Base true n.span, by simp [part, found, kind], ?_, ?_⟩
    · rw [eq] at h; exact h.bounds
    · rw [eq]; exact Full.Node.jsxSegments_self ..
  | qualified ctx span l r =>
    obtain ⟨left, last, eq, bound, before, base, spanEq⟩ :=
      part_join (ctx := ctx) (span := span) (r := r) (base := Full.Node.inContext ctx l .identifier (.derived .nil)) true h
    refine ⟨_, eq, bound, before, _, base, .ident ctx l, ?_⟩
    simp [spanEq, JoinKind, Full.Node.inContext, Full.Node.jsxSegments_namespace,
      Full.Node.jsxSegments_identifier]
  | dot ctx span r inner =>
    obtain ⟨left, last, eq, bound, before, base, spanEq⟩ :=
      part_join (ctx := ctx) (span := span) (r := r) false h
    refine ⟨_, eq, bound, before, _, base, inner, ?_⟩
    simp [spanEq, JoinKind, Full.Node.inContext, Full.Node.jsxSegments_member,
      Full.Node.jsxSegments_identifier]

private theorem spelling_eq (src : Slice U8) (i j : text.Span)
    (hi : Bounded (specSource src) i) (hj : Bounded (specSource src) j) :
    spelling src i j = ok ((specSpan i).bytes (specSource src) == (specSpan j).bytes (specSource src)) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (check.same_name_spec src i j hi hj)
  have li := hi.1
  have lj := hj.1
  have ui := hi.2
  have uj := hj.2
  simp only [specSource, List.length_map] at ui uj
  simp [spelling, eq, li, lj, ui, uj]

private theorem step_ne_base (ns word : Bool) : JoinKind ns ≠ BaseKind word := by
  cases ns <;> cases word <;> decide

private theorem loop_spec (src : Slice U8) (s : full.Parser) (i j : full.NodeId) (a b : Full.Node)
    (ha : full.Means (specSource src) s i a) (hb : full.Means (specSource src) s j b)
    (sa : Full.JsxName a) (sb : Full.JsxName b) :
    equal_loop src s i j = ok (Full.jsxNamesMatch (specSource src) a b) := by
  obtain ⟨x, ex, good⟩ := part_spec ha sa
  obtain ⟨y, ey, valid⟩ := part_spec hb sb
  rw [equal_loop, ex, Std.bind_ok, ey, Std.bind_ok]
  cases x with
  | Base word sp =>
    obtain ⟨bound, sx⟩ := good
    cases y with
    | Base other sq =>
      obtain ⟨limit, sy⟩ := valid
      have es := spelling_eq src sp sq bound limit
      cases word <;> cases other <;> simp [es, Full.jsxNamesMatch, sx, sy, BaseKind]
      all_goals exact Bool.eq_iff_iff.mpr (by simp)
    | Step ns left sq =>
      obtain ⟨_, _, _, _, _, sy⟩ := valid
      simp [Full.jsxNamesMatch, sx, sy, Ne.symm (step_ne_base ns word)]
  | Step ns left sp =>
    obtain ⟨bound, lt, lhs, leftId, leftShape, sx⟩ := good
    cases y with
    | Base word sq =>
      obtain ⟨_, sy⟩ := valid
      simp [Full.jsxNamesMatch, sx, sy, step_ne_base ns word]
    | Step other right sq =>
      obtain ⟨limit, rt, rhs, rightId, rightShape, sy⟩ := valid
      have es := spelling_eq src sp sq bound limit
      have next := loop_spec src s left right lhs rhs leftId rightId leftShape rightShape
      have before : full.NodeId.before left i = ok true := by
        simp [full.NodeId.before]; scalar_tac
      have second : full.NodeId.before right j = ok true := by
        simp [full.NodeId.before]; scalar_tac
      cases ns <;> cases other <;>
        simp [es, before, second, next, Full.jsxNamesMatch, sx, sy, JoinKind]
      all_goals split <;> simp_all
termination_by i.val
decreasing_by exact lt

theorem equal_spec {src : Slice U8} {i j : full.NodeId} {a b : Full.Node}
    (ha : full.Means (specSource src) s i a) (hb : full.Means (specSource src) s j b)
    (sa : Full.JsxName a) (sb : Full.JsxName b) :
    equal src s i j = ok (Full.jsxNamesMatch (specSource src) a b) :=
  loop_spec src s i j a b ha hb sa sb

theorem equal_parent {src : Slice U8} {i j : full.NodeId} {a b : Full.Node}
    (ha : full.Means (specSource src) s i a) (hb : full.Means (specSource src) s j b)
    (sa : Full.JsxName a) (sb : Full.JsxName b) :
    equal src s i j = ok (a.jsxKey (specSource src) == b.jsxKey (specSource src)) := by
  rw [equal_spec ha hb sa sb]
  apply congrArg (fun x : Bool => ok x)
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, Full.jsxNamesMatch_iff, Full.jsxKey_iff])

end seedbed_typescript.parser.driver.jsx_key
