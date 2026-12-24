import Proofs.TypeScript.Check.FullFlowBoundary
import Proofs.TypeScript.Check.FullSite
import Proofs.TypeScript.Parser.FullCheckListLoop
import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckDirectiveRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.strict

open Spec.TypeScript
open parser.full check_stack check_view source_file

private theorem cooked_spec (src : Slice U8) (span : text.Span) :
    spelled src span true ⦃ r => r =
      Full.strictText (specSource src) true (specSpan span) ⦄ := by
  let word := Array.to_slice (Array.make 10#usize [117#u8, 115#u8, 101#u8, 32#u8, 115#u8, 116#u8,
    114#u8, 105#u8, 99#u8, 116#u8])
  have same : specSource word = Initial.ascii "use strict" := by rfl
  rw [spelled, Full.strictText, ← same]
  simp only [↓reduceIte, lift, Std.bind_ok]
  apply WP.spec_mono (check_keys.spells_spec src span .Quoted word)
  rintro _ rfl
  change ((replayStringLiteral (specSource src) (specSpan span)).map StringLiteral.value ==
    some (specSource word)) = _
  cases replayStringLiteral (specSource src) (specSpan span) <;> rfl

private theorem raw_spec (src : Slice U8) (span : text.Span) :
    spelled src span false ⦃ r => r =
      Full.strictText (specSource src) false (specSpan span) ⦄ := by
  let one := Array.to_slice (Array.make 12#usize [39#u8, 117#u8, 115#u8, 101#u8, 32#u8, 115#u8,
    116#u8, 114#u8, 105#u8, 99#u8, 116#u8, 39#u8])
  let two := Array.to_slice (Array.make 12#usize [34#u8, 117#u8, 115#u8, 101#u8, 32#u8, 115#u8,
    116#u8, 114#u8, 105#u8, 99#u8, 116#u8, 34#u8])
  have first : specSource one = Initial.ascii "'use strict'" := by rfl
  have second : specSource two = Initial.ascii "\"use strict\"" := by rfl
  rw [spelled, Full.strictText, ← first, ← second]
  simp only [Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok]
  apply WP.spec_bind (check_keys.spells_spec src span .Raw one)
  rintro _ rfl
  change (if ((specSpan span).bytes (specSource src) == specSource one) = true then _ else _) ⦃ _ ⦄
  cases (specSpan span).bytes (specSource src) == specSource one with
  | true => exact (WP.spec_ok _).mpr rfl
  | false => exact check_keys.spells_spec src span .Raw two

theorem spelled_spec (src : Slice U8) (span : text.Span) (cooked : Bool) :
    spelled src span cooked ⦃ r => r =
      Full.strictText (specSource src) cooked (specSpan span) ⦄ := by
  cases cooked with
  | true => exact cooked_spec src span
  | false => exact raw_spec src span

private theorem text_eq (t : Tag) : text t = ok (t.view == .stringLiteral) := by
  cases t <;> rfl

private theorem listed_eq (t : Tag) : listed t = ok (Full.DirectiveCheck.listed t.view) := by
  cases t <;> rfl

def Directive.view : Directive → Full.DirectiveCheck.Directive
  | .Missing => .missing
  | .Other => .other
  | .Strict => .strict

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem shape (src : Slice U8) (x : SourceFile) (h : Handle) (t : Tag) (cooked : Bool) :
    directive src x h t cooked = (if t.view == .expressionStatement then do
      let o ← roles.read x h 10#usize
      match o with
      | none => ok Directive.Missing
      | some value => do
        let b1 ← text value.tag
        if b1 then do
          let b2 ← spelled src value.span cooked
          if b2 then ok Directive.Strict else ok Directive.Other
        else ok Directive.Missing
    else ok Directive.Missing) := by
  cases t <;> simp only [directive.eq_def, Std.bind_ok] <;> rfl

private theorem directive_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (cooked : Bool) {info : Header} (hdr : HeaderRel info n) :
    directive src x h info.tag cooked ⦃ r => r.view =
      Full.DirectiveCheck.directive (specSource src) cooked n ⦄ := by
  rw [shape, hdr.tag, Full.DirectiveCheck.directive]
  cases n.kind == .expressionStatement with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 10#usize) (role := "expression") all node rfl)
    intro got found
    generalize n.atRole "expression" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some key value child =>
      dsimp only
      rw [text_eq, child.tag, Std.bind_ok]
      cases value.kind == .stringLiteral with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        simp only [↓reduceIte]
        rw [← child.span]
        apply WP.spec_bind (spelled_spec src key.span cooked)
        rintro _ rfl
        cases Full.strictText (specSource src) cooked (specSpan key.span) <;>
          exact (WP.spec_ok _).mpr rfl

private def scanLoop (src : Slice U8) (x : SourceFile) (h : Handle) (cooked : Bool) :
    ListLoop Unit (Option text.Span) where
  run i _ := leading_loop i src x h cooked
  done _ _ := ok none
  body i _ k := do
    let o ← header x k
    match o with
    | none =>
      let j ← i + 1#usize
      leading_loop j src x h cooked
    | some info =>
      let d ← directive src x k info.tag cooked
      match d with
      | .Missing => ok none
      | .Other =>
        let j ← i + 1#usize
        leading_loop j src x h cooked
      | .Strict => ok (some info.span)

private theorem unroll (src : Slice U8) (x : SourceFile) (h : Handle) (cooked : Bool) :
    (scanLoop src x h cooked).Unroll x h 0#usize := by
  intro i st
  simp only [scanLoop]
  rw [leading_loop]
  rfl

private theorem leading_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (cooked : Bool)
    (pos : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "statements") :
    leading src x h cooked ⦃ r => r.map specSpan =
      Full.DirectiveCheck.leading (specSource src) cooked (n.childrenAt "statements") ⦄ := by
  rw [leading]
  let goal := Full.DirectiveCheck.leading (specSource src) cooked (n.childrenAt "statements")
  refine ListLoop.correct (scanLoop src x h cooked) all node pos (unroll src x h cooked)
    (fun _ _ ps => Full.DirectiveCheck.leading (specSource src) cooked ps = goal)
    (fun r => r.map specSpan = goal) ?_ ?_ 0#usize () rfl
  · intro i st eq
    exact (WP.spec_ok _).mpr eq
  · intro i st k v vs eq present room again
    simp only [scanLoop]
    rw [Full.DirectiveCheck.leading] at eq
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (directive_spec all present cooked hdr)
    intro d same
    rw [← same] at eq
    cases d with
    | Missing => exact (WP.spec_ok _).mpr eq
    | Strict => exact (WP.spec_ok _).mpr ((congrArg some hdr.span).trans eq)
    | Other =>
      dsimp only
      step as ⟨j, move⟩
      exact again j () move eq

theorem prologue_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (cooked : Bool) :
    prologue src x h cooked ⦃ r => r.map specSpan =
      Full.directiveSpan (specSource src) cooked n ⦄ := by
  rw [prologue, Full.DirectiveCheck.span_eq]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  dsimp only
  rw [listed_eq, hdr.tag, Std.bind_ok]
  cases on : Full.DirectiveCheck.listed n.kind with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply leading_spec all node cooked
    generalize n.kind = k at on ⊢
    cases k <;> first | contradiction | rfl

private def Region.of : Full.Kind → Region
  | .classDeclaration | .classExpression => .Class
  | .sourceFile | .moduleBlock => .Module
  | .block => .Block
  | _ => .Other

private theorem region_eq (t : Tag) : region t = ok (.of t.view) := by
  cases t <;> simp only [region, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private def inside (path : List Full.Ancestor) : Bool :=
  path.head?.any (fun a => a.role == "body" && a.parent.kind.jumpBoundary)

private theorem enters_eq (src : Source) (path : List Full.Ancestor) (n : Full.Node) :
    Full.entersStrict src path n = match Region.of n.kind with
      | .Class => true
      | .Module => (Full.directiveSpan src false n).isSome
      | .Block => inside path && (Full.directiveSpan src false n).isSome
      | .Other => false := by
  rw [Full.entersStrict]
  cases n.kind <;> rfl

private theorem body_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (i : Usize) :
    body x s i ⦃ r => r = inside ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [body, inside, List.head?_drop]
  apply WP.spec_bind (path.ancestor i)
  intro got hv
  generalize (Full.CheckCursor.path fs)[i.val]? = ancestor at hv ⊢
  cases hv with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some frame parent key present role =>
    dsimp only
    rw [site.role_eq role 21#usize "body" rfl, Std.bind_ok, Option.any_some]
    cases key == "body" with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      dsimp only
      rw [flow.is_boundary_eq, hdr.tag]
      exact (WP.spec_ok _).mpr rfl

private theorem enters_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (i : Usize) :
    enters src x h s i ⦃ r => r = Full.entersStrict (specSource src)
      ((Full.CheckCursor.path fs).drop i.val) n ⦄ := by
  have found : (do
      let o ← prologue src x h false
      ok (core.option.Option.is_some o)) ⦃ r =>
        r = (Full.directiveSpan (specSource src) false n).isSome ⦄ := by
    apply WP.spec_bind (prologue_spec all node false)
    intro got eq
    rw [← eq]
    cases got <;> exact (WP.spec_ok _).mpr rfl
  rw [enters, enters_eq]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  dsimp only
  rw [region_eq, hdr.tag, Std.bind_ok]
  cases Region.of n.kind with
  | Class => exact (WP.spec_ok _).mpr rfl
  | Other => exact (WP.spec_ok _).mpr rfl
  | Module => exact found
  | Block =>
    apply WP.spec_bind (body_spec all path i)
    rintro _ rfl
    cases inside ((Full.CheckCursor.path fs).drop i.val) with
    | false => exact (WP.spec_ok _).mpr rfl
    | true => exact found

private theorem inherited_loop_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (i : Usize) :
    inherited_loop src x s i ⦃ r => r = Full.inheritedStrict (specSource src)
      ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [inherited_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    step as ⟨j, move⟩
    apply WP.spec_bind (path.ancestor i)
    rw [List.drop_eq_getElem_cons inside, Full.inheritedStrict, List.getElem?_eq_getElem inside]
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor
    intro got hv
    cases hv with
    | some present _ =>
      apply WP.spec_bind (enters_spec all present path j)
      intro r eq
      rw [move] at eq
      dsimp only
      rw [← eq]
      cases r with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        rw [← move]
        exact inherited_loop_spec all path j
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem strict_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (external : x.external.isSome = env.externalModule) :
    strict src x h s ⦃ r => r = (Full.Visit.mk n (Full.CheckCursor.path fs)).strict env ⦄ := by
  rw [strict, Full.Visit.strict, ← external, bytes, SourceFile.indicator, Std.bind_ok]
  cases x.external with
  | some _ => exact (WP.spec_ok _).mpr rfl
  | none =>
    have own := enters_spec all node path 0#usize
    rw [show (0#usize).val = 0 from rfl, List.drop_zero] at own
    apply WP.spec_bind own
    rintro _ rfl
    dsimp only
    cases Full.entersStrict (specSource src) (Full.CheckCursor.path fs) n with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      have rest := inherited_loop_spec all path 0#usize
      rw [show (0#usize).val = 0 from rfl, List.drop_zero] at rest
      exact rest

end seedbed_typescript.check.strict
