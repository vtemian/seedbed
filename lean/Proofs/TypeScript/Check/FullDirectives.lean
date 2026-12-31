import Proofs.TypeScript.Check.FullJumpKey
import Proofs.TypeScript.Check.FullStrictMode
import Proofs.TypeScript.Parser.FullCheckFind
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.directives

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Hits.view (hits : Hits) : Full.DirectiveCheck.Result :=
  ⟨hits.parameter.map specSpan, hits.statement.map specSpan⟩

private def Site.of : Full.Kind → Site
  | .parameter => .Parameter
  | .expressionStatement => .Statement
  | _ => .Other

private theorem site_eq (t : Tag) : site t = ok (.of t.view) := by
  cases t <;> simp only [site, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem pattern_eq (t : Tag) :
    pattern t = ok (t.view == .arrayBindingPattern || t.view == .objectBindingPattern) := by
  cases t <;> rfl

private theorem block_eq (t : Tag) : block t = ok (t.view == .block) := by
  cases t <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem complex_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    complex x h ⦃ r => r = Full.nonSimple n ⦄ := by
  rw [complex, Full.nonSimple]
  apply WP.spec_bind (roles.first_spec (key := 7#usize) (role := "initializer") all node rfl)
  intro got found
  generalize n.atRole "initializer" = value at found ⊢
  cases found with
  | some _ => exact (WP.spec_ok _).mpr rfl
  | none =>
    apply WP.spec_bind (roles.first_spec (key := 3#usize) (role := "dotDotDotToken") all node rfl)
    intro got found
    generalize n.atRole "dotDotDotToken" = value at found ⊢
    cases found with
    | some _ => exact (WP.spec_ok _).mpr rfl
    | none =>
      apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
      intro got found
      generalize n.atRole "name" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | some hdr =>
        dsimp only
        rw [pattern_eq, hdr.tag]
        exact (WP.spec_ok _).mpr rfl

private def scanLoop (x : SourceFile) (h : Handle) (slot : Usize) : ListLoop Unit Bool where
  run i _ := any_in_loop i x h slot
  done _ _ := ok false
  body i _ k := do
    let b ← complex x k
    if b then ok true
    else
      let j ← i + 1#usize
      any_in_loop j x h slot

private theorem unroll (x : SourceFile) (h : Handle) (slot : Usize) :
    (scanLoop x h slot).Unroll x h slot := by
  intro i st
  simp only [scanLoop]
  rw [any_in_loop]
  rfl

private theorem any_complex_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    any_complex x h ⦃ r => r = (n.childrenAt "parameters").any Full.nonSimple ⦄ := by
  rw [any_complex]
  apply WP.spec_bind (roles.locate_spec (key := 20#usize) (role := "parameters") all node rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1]
    exact (WP.spec_ok _).mpr rfl
  | @some slot position =>
    let goal := (n.childrenAt "parameters").any Full.nonSimple
    refine ListLoop.correct (scanLoop x h slot) all node position (unroll x h slot)
      (fun _ _ ps => ps.any Full.nonSimple = goal) (fun r => r = goal) ?_ ?_ 0#usize () rfl
    · intro i st eq
      exact (WP.spec_ok _).mpr eq
    · intro i st k v vs eq present room again
      simp only [scanLoop]
      rw [List.any_cons] at eq
      apply WP.spec_bind (complex_spec all present)
      rintro _ rfl
      cases hit : Full.nonSimple v with
      | true =>
        rw [hit] at eq
        exact (WP.spec_ok _).mpr eq
      | false =>
        rw [hit] at eq
        simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨j, move⟩
        exact again j () move eq

private theorem parameter_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (span : text.Span)
    (same : specSpan span = n.span) (cooked : Bool) :
    parameter src x h s (span, cooked) ⦃ r => r.map specSpan =
      Full.DirectiveCheck.parameter (specSource src) n (Full.CheckCursor.path fs) cooked ⦄ := by
  rw [parameter, Full.DirectiveCheck.parameter]
  apply WP.spec_bind (complex_spec all node)
  rintro _ rfl
  cases Full.nonSimple n with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (path.ancestor 0#usize)
    intro got hv
    rw [show (0#usize).val = 0 from rfl, ← List.head?_eq_getElem?] at hv
    generalize (Full.CheckCursor.path fs).head? = ancestor at hv ⊢
    cases hv with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some frame owner key present role =>
      dsimp only
      rw [site.role_eq role 20#usize "parameters" rfl, Std.bind_ok, Option.bind_some]
      cases key == "parameters" with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (all.header present)
        rintro _ ⟨info, rfl, hdr⟩
        dsimp only
        rw [jump.callable_eq, hdr.tag, Std.bind_ok]
        cases owner.kind.callable with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (roles.first_spec (key := 21#usize) (role := "body") all present rfl)
          intro got found
          generalize owner.atRole "body" = value at found ⊢
          cases found with
          | none => exact (WP.spec_ok _).mpr rfl
          | some child =>
            rw [Option.bind_some]
            apply WP.spec_bind (strict.prologue_spec all child cooked)
            intro got eq
            rw [← eq]
            cases got with
            | none => exact (WP.spec_ok _).mpr rfl
            | some _ => exact (WP.spec_ok _).mpr (congrArg some same)

private theorem same_eq (a b : text.Span) : same a b = ok (specSpan a == specSpan b) := by
  rw [same]
  by_cases first : a.start = b.start
  · by_cases last : a.stop = b.stop
    · simp [specSpan, first, last]
    · have ne : a.stop.val ≠ b.stop.val := by scalar_tac
      simp [specSpan, first, last, ne]
  · have ne : a.start.val ≠ b.start.val := by scalar_tac
    simp [specSpan, first, ne]

private theorem selected_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (span : text.Span) :
    selected src x h span ⦃ r => r =
      (Full.directiveSpan (specSource src) true n == some (specSpan span)) ⦄ := by
  rw [selected]
  apply WP.spec_bind (strict.prologue_spec all node true)
  intro got eq
  rw [← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr rfl
  | some at_ =>
    dsimp only
    rw [same_eq]
    exact (WP.spec_ok _).mpr rfl

private theorem within_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) :
    within x s ⦃ r => ChildView (specSource src) x r
      (Full.DirectiveCheck.within (Full.CheckCursor.path fs)) ⦄ := by
  rw [within, Full.DirectiveCheck.within]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got hv
  rw [show (0#usize).val = 0 from rfl, ← List.head?_eq_getElem?] at hv
  generalize (Full.CheckCursor.path fs).head? = ancestor at hv ⊢
  cases hv with
  | none => exact (WP.spec_ok _).mpr .none
  | @some frame body key inner role =>
    apply WP.spec_bind (all.header inner)
    rintro _ ⟨info, rfl, hdr⟩
    dsimp only
    rw [block_eq, hdr.tag, Std.bind_ok, Option.bind_some]
    cases body.kind == .block with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (path.ancestor 1#usize)
      intro got hv
      rw [show (1#usize).val = 1 from rfl] at hv
      generalize (Full.CheckCursor.path fs)[1]? = ancestor at hv ⊢
      cases hv with
      | none => exact (WP.spec_ok _).mpr .none
      | @some outer owner key present role =>
        dsimp only
        rw [site.role_eq role 21#usize "body" rfl, Std.bind_ok, Option.bind_some]
        cases key == "body" with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (all.header present)
          rintro _ ⟨above, rfl, over⟩
          dsimp only
          rw [jump.callable_eq, over.tag, Std.bind_ok]
          cases owner.kind.callable with
          | false => exact (WP.spec_ok _).mpr .none
          | true =>
            simp only [↓reduceIte]
            apply WP.spec_bind (any_complex_spec all present)
            rintro _ rfl
            cases (owner.childrenAt "parameters").any Full.nonSimple with
            | false => exact (WP.spec_ok _).mpr .none
            | true => exact (WP.spec_ok _).mpr (.some inner)

private theorem statement_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (span : text.Span)
    (same : specSpan span = n.span) :
    statement src x s span ⦃ r => r.map specSpan =
      Full.DirectiveCheck.placed (specSource src) n (Full.CheckCursor.path fs) ⦄ := by
  rw [statement, Full.DirectiveCheck.placed, ← same]
  apply WP.spec_bind (within_spec all path)
  intro got found
  generalize Full.DirectiveCheck.within (Full.CheckCursor.path fs) = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key body present =>
    rw [Option.bind_some]
    apply WP.spec_bind (selected_spec all present span)
    rintro _ rfl
    cases Full.directiveSpan (specSource src) true body == some (specSpan span) <;>
      exact (WP.spec_ok _).mpr rfl

theorem check_directives_using (all : Complete (specSource src) x)
    (seen : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_directives src x h info s ⦃ r =>
      r.view = Full.DirectiveCheck.result env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_directives, Full.DirectiveCheck.result_eq, Full.DirectiveCheck.evaluate, bytes]
  dsimp only
  rw [site_eq, hdr.tag, Std.bind_ok]
  by_cases a : n.kind = .parameter
  · rw [a]
    apply WP.spec_bind (parameter_spec all seen path info.span hdr.span true)
    intro got eq
    change hits got none ⦃ r => r.view = ⟨_, none⟩ ⦄
    rw [← eq]
    exact (WP.spec_ok _).mpr rfl
  · by_cases b : n.kind = .expressionStatement
    · rw [b]
      apply WP.spec_bind (statement_spec all path info.span hdr.span)
      intro got eq
      change hits none got ⦃ r => r.view = ⟨none, _⟩ ⦄
      rw [← eq]
      exact (WP.spec_ok _).mpr rfl
    · have other : Site.of n.kind = .Other := by
        generalize n.kind = k at a b
        cases k <;> first | contradiction | rfl
      rw [other, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b]
      exact (WP.spec_ok _).mpr rfl

theorem strict_parameter_spec (all : Complete (specSource src) x)
    (seen : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs) :
    strict_parameter src x h info s ⦃ r => r.map specSpan =
      if n.kind == .parameter then
        Full.DirectiveCheck.parameter (specSource src) n (Full.CheckCursor.path fs) false
      else none ⦄ := by
  rw [strict_parameter, site_eq, hdr.tag, Std.bind_ok]
  by_cases a : n.kind = .parameter
  · rw [a]
    exact parameter_spec all seen path info.span hdr.span false
  · rw [beq_eq_false_iff_ne.mpr a]
    by_cases b : n.kind = .expressionStatement
    · rw [b]
      exact (WP.spec_ok _).mpr rfl
    · have other : Site.of n.kind = .Other := by
        generalize n.kind = k at a b
        cases k <;> first | contradiction | rfl
      rw [other]
      exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.directives
