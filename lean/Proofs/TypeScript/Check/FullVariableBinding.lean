import Proofs.TypeScript.Check.FullVariableList
import Proofs.TypeScript.Check.FullBindingOwner
import Proofs.TypeScript.Check.FullReference
import Proofs.TypeScript.Check.FullSite
import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckBindingRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.variable_binding

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Hits.view (hits : Hits) : Full.VariableCheck.Binding :=
  ⟨hits.missing_initializer.map specSpan, hits.destructuring.map specSpan,
    hits.resource_pattern.map specSpan, hits.definite_initializer.map specSpan,
    hits.definite_type.map specSpan, hits.definite_context.map specSpan,
    hits.let_name.map specSpan⟩

def Fault.view : Fault → Full.VariableCheck.BindingFault
  | .Missing => .missing
  | .Destructuring => .destructuring
  | .Resource => .resource
  | .Initializer => .initializer
  | .Untyped => .untyped
  | .Context => .context

def Site.view (place : Site) : Full.VariableCheck.Site :=
  ⟨place.kind.spec, place.ambient, place.iterates, place.direct⟩

def Report.view (issue : Report) : Full.VariableCheck.BindingFault × Span :=
  (issue.fault.view, specSpan issue.span)

def Hop.view : Hop → Full.VariableCheck.Hop
  | .Climb => .climb
  | .Declared => .declared
  | .Stop => .stop

private theorem declaration_eq (t : Tag) :
    declaration t = ok (t.view == .variableDeclaration) := by
  cases t <;> rfl

private theorem constant_eq (k : DeclarationKind) : constant k = ok (k.spec == .const) := by
  cases k <;> rfl

private theorem variable_eq (k : DeclarationKind) : «variable» k = ok (k.spec == .var) := by
  cases k <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node} {s : Stack}
    {fs : List Full.CheckCursor.Frame}

private theorem site_spec (all : Complete src x) (path : (projection src x).Path s fs)
    {info : Header} (hdr : HeaderRel info n) :
    site x s info ⦃ r => r.map Site.view =
      Full.VariableCheck.site n (Full.CheckCursor.path fs) ⦄ := by
  have above := signatures.parent_spec path 1#usize
  rw [List.head?_drop, show (1#usize).val = 1 from rfl] at above
  rw [site, Full.VariableCheck.site]
  apply WP.spec_bind (signatures.owner_spec path)
  intro owner first
  generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = a at first ⊢
  cases first with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some _ inner present =>
    apply WP.spec_bind above
    intro outer second
    generalize (Full.CheckCursor.path fs)[1]?.map Full.Ancestor.parent = b at second ⊢
    cases second with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some _ top upper =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨near, rfl, close⟩
      simp only [variable_list.list_eq, close.tag, Std.bind_ok, ← variable_list.kind_eq close]
      cases inner.kind == .variableDeclarationList with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        simp only [↓reduceIte]
        cases near.flags.declaration with
        | none => exact (WP.spec_ok _).mpr rfl
        | some kind =>
          apply WP.spec_bind (all.header upper)
          rintro _ ⟨far, rfl, distant⟩
          simp only [reference.iteration_eq, variable_list.statement_eq, distant.tag,
            signatures.ambient_eq hdr, signatures.ambient_eq close]
          cases n.flags.ambient <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Option.map_some,
              Bool.true_or, Bool.false_or] <;> exact (WP.spec_ok _).mpr rfl

private theorem named_spec (place : Site) (key : Tag) (initialized : Bool) :
    named place key initialized ⦃ r => r.map Fault.view =
      Full.VariableCheck.keyed place.view key.view initialized ⦄ := by
  obtain ⟨kind, ambient, iterates, direct⟩ := place
  simp only [named, uninitialized, parameter_check.pattern_eq, variable_list.resource_eq,
    constant_eq, Std.bind_ok, Full.VariableCheck.keyed, Site.view]
  generalize key.view.bindingPattern = shape
  cases shape <;> cases kind <;> cases initialized <;> cases iterates <;> cases ambient <;>
    exact (WP.spec_ok _).mpr rfl

private theorem definite_spec (place : Site) (initialized typed : Bool) :
    definite place initialized typed ⦃ r => r.map Fault.view =
      Full.VariableCheck.definite place.view initialized typed ⦄ := by
  obtain ⟨kind, ambient, iterates, direct⟩ := place
  cases initialized <;> cases typed <;> cases ambient <;> cases direct <;>
    exact (WP.spec_ok _).mpr rfl

private theorem asserted_spec (all : Complete src x) (node : At src x h n) (place : Site)
    (initialized : Bool) :
    asserted x h place initialized ⦃ r => r.map Report.view =
      Full.VariableCheck.asserted n place.view initialized ⦄ := by
  rw [asserted, Full.VariableCheck.asserted]
  apply WP.spec_bind (roles.read_spec (key := 24#usize) (role := "exclamationToken") all node rfl)
  intro got found
  generalize n.atRole "exclamationToken" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | some bang =>
    apply WP.spec_bind (signatures.has_spec (key := 6#usize) (role := "type") all node rfl)
    rintro _ rfl
    apply WP.spec_bind (definite_spec place initialized (n.hasRole "type"))
    intro fault eq
    rw [Option.bind_some, ← eq, ← bang.span]
    cases fault <;> exact (WP.spec_ok _).mpr rfl

private theorem report_spec (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) {info : Header} (hdr : HeaderRel info n) :
    report x h s info ⦃ r => r.map Report.view =
      Full.VariableCheck.issue n (Full.CheckCursor.path fs) ⦄ := by
  rw [report, Full.VariableCheck.issue]
  apply WP.spec_bind (site_spec all path hdr)
  intro got eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr rfl
  | some place =>
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
    intro word found
    rw [Option.map_some, Option.bind_some]
    generalize n.atRole "name" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some key =>
      apply WP.spec_bind (signatures.has_spec (key := 7#usize) (role := "initializer") all node rfl)
      rintro _ rfl
      rw [Option.bind_some, ← key.tag]
      apply WP.spec_bind (named_spec place _ (n.hasRole "initializer"))
      intro fault same
      rw [← same]
      cases fault with
      | none => exact asserted_spec all node place (n.hasRole "initializer")
      | some code => exact (WP.spec_ok _).mpr (congrArg (fun p => some (code.view, p)) key.span)

private theorem hop_spec (inner outer : Tag) :
    hop inner outer ⦃ r => r.view = Full.VariableCheck.hop inner.view outer.view ⦄ := by
  simp only [hop, parameter_check.element_eq, parameter_check.pattern_eq, declaration_eq,
    variable_list.list_eq, Std.bind_ok, Full.VariableCheck.hop]
  cases inner.view == .bindingElement <;> cases outer.view.bindingPattern <;>
    cases inner.view == .variableDeclaration <;> cases outer.view == .variableDeclarationList <;>
    exact (WP.spec_ok _).mpr rfl

private theorem declared_by_loop_spec (all : Complete src x)
    (path : (projection src x).Path s fs) (i : Usize) :
    declared_by_loop x s i ⦃ r => r.map DeclarationKind.spec =
      Full.variableOwner ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  have room : (Full.CheckCursor.path fs).length ≤ Usize.max := by
    obtain ⟨size, _, len⟩ := parser.file.result_of_spec path.depth
    scalar_tac
  rw [declared_by_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    have atParent := path.ancestor i
    rw [List.getElem?_eq_getElem inside] at atParent
    rw [List.drop_eq_getElem_cons inside]
    apply WP.spec_bind atParent
    intro frame valid
    generalize (Full.CheckCursor.path fs)[i.val] = first at valid ⊢
    obtain ⟨parent, role⟩ := first
    cases valid with
    | some present key =>
      step as ⟨j, hj⟩
      rw [← hj]
      have next := path.ancestor j
      apply WP.spec_bind next
      intro outer above
      by_cases more : j.val < (Full.CheckCursor.path fs).length
      · rw [List.getElem?_eq_getElem more] at above
        rw [List.drop_eq_getElem_cons more, Full.VariableCheck.owner_step]
        generalize (Full.CheckCursor.path fs)[j.val] = second at above ⊢
        obtain ⟨grand, label⟩ := second
        cases above with
        | some upper _ =>
          simp only [site.role_eq key 4#usize "name" rfl, Std.bind_ok]
          cases role == "name" with
          | false => exact (WP.spec_ok _).mpr rfl
          | true =>
            apply WP.spec_bind (all.header present)
            rintro _ ⟨near, rfl, close⟩
            apply WP.spec_bind (all.header upper)
            rintro _ ⟨far, rfl, distant⟩
            apply WP.spec_bind (hop_spec near.tag far.tag)
            intro move eq
            rw [close.tag, distant.tag] at eq
            rw [← eq]
            cases move with
            | Stop => exact (WP.spec_ok _).mpr rfl
            | Declared => exact (WP.spec_ok _).mpr (variable_list.kind_eq distant)
            | Climb =>
              dsimp only [Hop.view]
              have fits : i.val + 2 ≤ Usize.max := by scalar_tac
              step as ⟨k, hk⟩
              rw [show j.val + 1 = k.val by scalar_tac]
              exact declared_by_loop_spec all path k
      · rw [List.getElem?_eq_none (by scalar_tac)] at above
        rw [List.drop_eq_nil_of_le (by scalar_tac)]
        cases above
        exact (WP.spec_ok _).mpr rfl
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

private theorem let_name_spec (bytes : Slice U8) (all : Complete (specSource bytes) x)
    (path : (projection (specSource bytes) x).Path s fs) {info : Header}
    (hdr : HeaderRel info n) (env : Full.CheckEnv) (text : env.src = specSource bytes) :
    let_name bytes x s info ⦃ r => r.map specSpan =
      Full.VariableCheck.letName env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  let word := Array.to_slice (Array.make 3#usize [108#u8, 101#u8, 116#u8])
  have spelled : check_keys.spells bytes info.span .Scalar word ⦃ r =>
      r = (replayName (specSource bytes) n.span.start n.span.stop ==
        some (Initial.ascii "let")) ⦄ := by
    have same : specSource word = Initial.ascii "let" := by rfl
    rw [← same, ← hdr.span]
    exact check_keys.spells_spec bytes info.span .Scalar word
  rw [let_name, signatures.identifier_tag_eq, hdr.tag, Std.bind_ok, Full.VariableCheck.letName,
    text, Full.Node.identifierIs]
  dsimp only
  cases n.kind == .identifier with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [lift, Std.bind_ok, ↓reduceIte, Bool.true_and]
    apply WP.spec_bind spelled
    rintro _ rfl
    cases replayName (specSource bytes) n.span.start n.span.stop == some (Initial.ascii "let") with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      have owned := declared_by_loop_spec all path 0#usize
      rw [show (0#usize).val = 0 from rfl, List.drop_zero] at owned
      apply WP.spec_bind owned
      intro got eq
      rw [← eq]
      cases got with
      | none => exact (WP.spec_ok _).mpr rfl
      | some kind =>
        simp only [variable_eq, Std.bind_ok, Option.map_some, Option.any_some, Bool.true_and]
        cases kind.spec == .var
        · exact (WP.spec_ok _).mpr (congrArg some hdr.span)
        · exact (WP.spec_ok _).mpr rfl

theorem check_variable_binding_using (bytes : Slice U8)
    (all : Complete (specSource bytes) x) (seen : At (specSource bytes) x h n)
    (path : (projection (specSource bytes) x).Path s fs)
    (env : Full.CheckEnv) (text : env.src = specSource bytes) :
    check_variable_binding bytes x h s ⦃ r =>
      r.view = Full.VariableCheck.bindingRuns env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_variable_binding, Full.VariableCheck.binding_eq, Full.VariableCheck.binding]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [declaration_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .variableDeclaration with
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (report_spec all seen path hdr)
    intro got eq
    rw [← eq]
    cases got with
    | none => exact (WP.spec_ok _).mpr rfl
    | some issue =>
      obtain ⟨code, span⟩ := issue
      cases code <;> simp only [located, empty, Std.bind_ok] <;> exact (WP.spec_ok _).mpr rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (let_name_spec bytes all path hdr env text)
    intro got eq
    rw [← eq]
    simp only [empty, Std.bind_ok]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.variable_binding
