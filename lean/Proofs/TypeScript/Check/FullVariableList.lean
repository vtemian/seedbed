import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.FullChoiceAngleListBody
import Spec.TypeScript.Full.CheckVariableRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.variable_list

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Hits.view (hits : Hits) : Full.VariableCheck.Shape :=
  ⟨hits.empty.map specSpan, hits.trailing_comma.map specSpan, hits.resource_in.map specSpan,
    hits.ambient_resource.map specSpan, hits.case_resource.map specSpan⟩

def Fault.view : Fault → Full.VariableCheck.Fault
  | .Loop => .loop
  | .Ambient => .ambient
  | .Case => .inClause
  | .Allowed => .allowed

theorem list_eq (t : Tag) : list t = ok (t.view == .variableDeclarationList) := by
  cases t <;> rfl

theorem statement_eq (t : Tag) : statement t = ok (t.view == .variableStatement) := by
  cases t <;> rfl

theorem for_in_eq (t : Tag) : for_in t = ok (t.view == .forInStatement) := by
  cases t <;> rfl

private theorem clause_eq (t : Tag) :
    clause t = ok (t.view == .caseClause || t.view == .defaultClause) := by
  cases t <;> rfl

theorem resource_eq (k : DeclarationKind) : resource k = ok k.spec.resource := by
  cases k <;> rfl

theorem kind_eq {info : Header} {n : Full.Node} (hdr : HeaderRel info n) :
    info.flags.declaration.map DeclarationKind.spec = n.flags.declarationKind :=
  congrArg Full.Flags.declarationKind hdr.flags

theorem declared_eq {info : Header} {n : Full.Node} (hdr : HeaderRel info n) :
    declared info = ok (Full.VariableCheck.resource n.flags.declarationKind) := by
  rw [declared, ← kind_eq hdr]
  cases info.flags.declaration with
  | none => rfl
  | some kind => exact resource_eq kind

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node} {s : Stack}
    {fs : List Full.CheckCursor.Frame}

theorem in_clause_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    in_clause x s ⦃ r => r = Full.VariableCheck.clause (Full.CheckCursor.path fs) ⦄ := by
  rw [in_clause, Full.VariableCheck.clause, ← List.head?_drop]
  apply WP.spec_bind (signatures.parent_spec path 1#usize)
  rw [show (1#usize).val = 1 from rfl]
  intro owner found
  generalize ((Full.CheckCursor.path fs).drop 1).head?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [clause_eq, hdr.tag]
    exact (WP.spec_ok _).mpr rfl

private theorem fault_spec (all : Complete src x) (path : (projection src x).Path s fs)
    {info : Header} (hdr : HeaderRel info n) :
    fault x s info ⦃ r => r.view = Full.VariableCheck.fault n (Full.CheckCursor.path fs) ⦄ := by
  rw [fault, declared_eq hdr, Std.bind_ok, Full.VariableCheck.fault]
  cases Full.VariableCheck.resource n.flags.declarationKind with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (signatures.owner_spec path)
    intro owner found
    generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some _ parent present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨outer, rfl, seen⟩
      simp only [for_in_eq, statement_eq, seen.tag, Std.bind_ok, signatures.ambient_eq hdr]
      cases parent.kind == .forInStatement with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        cases parent.kind == .variableStatement with
        | false => cases n.flags.ambient <;> exact (WP.spec_ok _).mpr rfl
        | true =>
          apply WP.spec_bind (in_clause_spec all path)
          rintro _ rfl
          cases Full.VariableCheck.clause (Full.CheckCursor.path fs) <;>
            cases n.flags.ambient <;> exact (WP.spec_ok _).mpr rfl

theorem trailing_spec {m : ListMeta} {xs : Initial.Items Full.Node}
    (span : specSpan m.span = xs.span) (comma : m.trailing_comma = xs.trailingComma) :
    trailing m ⦃ r => r.map specSpan = Full.VariableCheck.comma xs ⦄ := by
  rw [trailing, Full.VariableCheck.comma, comma]
  cases xs.trailingComma with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (angle_list.previous_spec m.span.stop)
    intro start eq
    have stop : m.span.stop.val = xs.span.stop := congrArg Span.stop span
    apply (WP.spec_ok _).mpr
    simp only [Option.map_some, specSpan, eq, stop, ↓reduceIte]

private theorem blank_spec {m : ListMeta} {xs : Initial.Items Full.Node}
    (span : specSpan m.span = xs.span) (count : m.count.val = xs.values.length) :
    blank m ⦃ r => r.map specSpan = Full.VariableCheck.blank xs ⦄ := by
  rw [blank, Full.VariableCheck.blank]
  cases hv : xs.values with
  | nil =>
    rw [hv] at count
    have zero : m.count = 0#usize := by scalar_tac
    rw [zero]
    exact (WP.spec_ok _).mpr (congrArg some span)
  | cons a rest =>
    rw [hv, List.length_cons] at count
    have positive : ¬ m.count = 0#usize := by scalar_tac
    simp only [positive, ↓reduceIte]
    exact (WP.spec_ok _).mpr rfl

theorem check_variable_list_using (all : Complete src x) (seen : At src x h n)
    (path : (projection src x).Path s fs) (env : Full.CheckEnv) :
    check_variable_list x h s ⦃ r =>
      r.view = Full.VariableCheck.shapeRuns env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_variable_list, Full.VariableCheck.shape_eq, Full.VariableCheck.shape]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [list_eq, hdr.tag, Std.bind_ok]
  by_cases on : n.kind = .variableDeclarationList
  · have position : n.kind.layout[(0#usize).val]? = some (.many "declarations") := by
      rw [on]
      rfl
    rw [beq_iff_eq.mpr on]
    simp only [↓reduceIte]
    apply WP.spec_bind (many_spec all seen position)
    rintro _ ⟨m, xs, rfl, items, children, span, count, comma⟩
    rw [children] at count
    rw [items]
    apply WP.spec_bind (fault_spec all path hdr)
    intro issue found
    apply WP.spec_bind (blank_spec span count)
    intro a first
    apply WP.spec_bind (trailing_spec span comma)
    intro b second
    dsimp only
    rw [← found, ← first, ← second, ← hdr.span]
    cases issue <;> exact (WP.spec_ok _).mpr rfl
  · rw [beq_eq_false_iff_ne.mpr on]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.variable_list
