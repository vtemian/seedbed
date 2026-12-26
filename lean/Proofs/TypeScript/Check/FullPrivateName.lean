import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.FullSite
import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckPrivateNameRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.private_check

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Hits.view (hits : Hits) : Full.PrivateCheck.Result :=
  ⟨hits.reserved.map specSpan, hits.outside.map specSpan, hits.misplaced.map specSpan⟩

def Site.view : Site → Full.PrivateCheck.Site
  | .Access => .access
  | .Loop => .loop
  | .Operator => .operator
  | .Other => .other

def Place.view : Place → Full.PrivateCheck.Place
  | .Allowed => .allowed
  | .Outside => .outside
  | .Misplaced => .misplaced

private theorem private_eq (t : Tag) : «private» t = ok (t.view == .privateIdentifier) := by
  cases t <;> rfl

private theorem class_eq (t : Tag) : «class» t = ok (Full.PrivateCheck.classKind t.view) := by
  cases t <;> rfl

private theorem in_keyword_eq (t : Tag) : in_keyword t = ok (t.view == .inKeyword) := by
  cases t <;> rfl

private theorem site_of_spec (t : Tag) :
    site_of t ⦃ r => r.view = Full.PrivateCheck.site t.view ⦄ := by
  cases t <;> simp only [site_of, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node} {s : Stack}
    {fs : List Full.CheckCursor.Frame}

private theorem inside_class_loop_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (i : Usize) :
    inside_class_loop x s i ⦃ r => r =
      Full.PrivateCheck.enclosed ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [inside_class_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    apply WP.spec_bind (signatures.parent_spec path i)
    rw [List.drop_eq_getElem_cons inside, Full.PrivateCheck.enclosed, List.any_cons,
      List.head?_cons, Option.map_some]
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor
    intro owner found
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [class_eq, hdr.tag, Std.bind_ok]
      cases Full.PrivateCheck.classKind ancestor.parent.kind with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        step as ⟨j, hj⟩
        rw [← hj]
        exact inside_class_loop_spec all path j
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem inside_class_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    inside_class x s ⦃ r => r = Full.PrivateCheck.enclosed (Full.CheckCursor.path fs) ⦄ :=
  inside_class_loop_spec all path 0#usize

private theorem membership_spec (all : Complete src x) (node : At src x h n) (left : Bool) :
    membership x h left ⦃ r => r = Full.PrivateCheck.membership n left ⦄ := by
  rw [membership, Full.PrivateCheck.membership]
  cases left with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (roles.read_spec (key := 101#usize) (role := "operatorToken") all node rfl)
    intro op found
    generalize n.atRole "operatorToken" = answer at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some hdr =>
      simp only [in_keyword_eq, hdr.tag]
      exact (WP.spec_ok _).mpr rfl

private theorem within_spec (all : Complete src x) (node : At src x h n) (site : Site)
    (key left : Bool) :
    within x h site key left ⦃ r => r.view =
      Full.PrivateCheck.within n site.view key left ⦄ := by
  rw [within.eq_def]
  cases key with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    cases site with
    | Access | Loop | Other => exact (WP.spec_ok _).mpr rfl
    | Operator =>
      apply WP.spec_bind (membership_spec all node left)
      rintro _ rfl
      simp only [Full.PrivateCheck.within, Site.view, Bool.false_eq_true, ↓reduceIte]
      by_cases found : Full.PrivateCheck.membership n left = true <;>
        simp only [found, Bool.false_eq_true, ↓reduceIte] <;> exact (WP.spec_ok _).mpr rfl

private theorem place_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    place x s ⦃ r => r.view = Full.PrivateCheck.place (Full.CheckCursor.path fs) ⦄ := by
  have inner := inside_class_spec all path
  rw [place, Full.PrivateCheck.place]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got seen
  change (projection src x).Parent got (Full.CheckCursor.path fs)[0]? at seen
  rw [← List.head?_eq_getElem?] at seen
  generalize Full.PrivateCheck.enclosed (Full.CheckCursor.path fs) = inclass at inner ⊢
  generalize (Full.CheckCursor.path fs).head? = parent at seen ⊢
  cases seen with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some frame owner label present key =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (site_of_spec info.tag)
    intro code place
    rw [hdr.tag] at place
    simp only [site.role_eq key 4#usize "name" rfl, site.role_eq key 72#usize "left" rfl,
      Std.bind_ok, Full.PrivateCheck.headPlace, ← place]
    have rest (named : Bool) :
        (do
          let b ← inside_class x s
          if b then within x frame.parent code named (label == "left") else ok Place.Outside)
        ⦃ r => r.view = if !inclass then .outside
          else Full.PrivateCheck.within owner code.view named (label == "left") ⦄ := by
      apply WP.spec_bind inner
      intro b eq
      rw [eq]
      cases inclass with
      | false => exact (WP.spec_ok _).mpr rfl
      | true => exact within_spec all present code named (label == "left")
    cases label == "name" with
    | false => exact rest false
    | true =>
      cases code with
      | Access =>
        simp only [↓reduceIte, Std.bind_ok]
        exact rest true
      | Loop | Operator | Other =>
        simp only [↓reduceIte, Std.bind_ok, Bool.false_eq_true]
        exact (WP.spec_ok _).mpr rfl

private theorem reserved_spec (src : Slice U8) (span : text.Span) :
    reserved src span ⦃ r => r.map specSpan =
      Full.PrivateCheck.reservedName (specSource src) (specSpan span) ⦄ := by
  let word := Array.to_slice (Array.make 11#usize [99#u8, 111#u8, 110#u8, 115#u8, 116#u8, 114#u8,
    117#u8, 99#u8, 116#u8, 111#u8, 114#u8])
  have text : specSource word = Initial.ascii "constructor" := by rfl
  rw [reserved, lift, Std.bind_ok, Full.PrivateCheck.reservedName, ← text]
  apply WP.spec_bind (check_keys.spells_spec src span .Private word)
  rintro _ rfl
  change (if (Full.SourceKey.value (specSource src) (specSpan span) .privateName ==
    some (specSource word)) = true then ok (some span) else ok none) ⦃ _ ⦄
  by_cases hit : (Full.SourceKey.value (specSource src) (specSpan span) .privateName ==
      some (specSource word)) = true <;>
    simp only [hit, Bool.false_eq_true, ↓reduceIte] <;> exact (WP.spec_ok _).mpr rfl

theorem check_private_check_using (src : Slice U8) {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (all : Complete (specSource src) x) (seen : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_private_check src x h s ⦃ r =>
      r.view = Full.PrivateCheck.result env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_private_check]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [private_eq, hdr.tag, Std.bind_ok]
  cases on : n.kind == .privateIdentifier with
  | false =>
    rw [Full.PrivateCheck.absent env n _ on]
    exact (WP.spec_ok _).mpr rfl
  | true =>
    rw [Full.PrivateCheck.present env n _ on, bytes, ← hdr.span]
    apply WP.spec_bind (reserved_spec src info.span)
    intro word same
    rw [← same]
    apply WP.spec_bind (place_spec all path)
    intro spot eq
    rw [← eq]
    cases spot <;> exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.private_check
