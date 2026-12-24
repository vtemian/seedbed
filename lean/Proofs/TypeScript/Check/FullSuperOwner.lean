import Proofs.TypeScript.Check.FullChoiceAccessorCheckBody
import Proofs.TypeScript.Check.FullSite
import Spec.TypeScript.Full.CheckSuperRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.super_check

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Fault.view : Fault → Full.SuperCheck.Fault
  | .Computed => ⟨"computed", by decide⟩
  | .Call => ⟨"call", by decide⟩
  | .Member => ⟨"member", by decide⟩
  | .Base => ⟨"base", by decide⟩

theorem illegal_spec (call computed : Bool) :
    illegal call computed ⦃ r => r.view = Full.illegalSuper call computed ⦄ := by
  cases call <;> cases computed <;> exact (WP.spec_ok _).mpr rfl

namespace owner

variable {src : Source} {file : SourceFile} {h : Handle} {n : Full.Node}

private theorem static_tag_eq (tag : Tag) : static_tag tag = ok (tag.view == .staticKeyword) := by
  cases tag <;> rfl

private theorem marked_loop_spec (all : Complete src file) (incoming : At src file h n)
    (ctor : n.kind = .«constructor») (i : Usize) :
    marked_static_loop i file h ⦃ b => b =
      ((n.childrenAt "modifiers").drop i.val).any (·.kind == .staticKeyword) ⦄ := by
  rw [marked_static_loop]
  apply WP.spec_bind (roles.child_room_spec (k := 0#usize) (role := "modifiers")
    all incoming (by rw [ctor]; rfl) i)
  rintro r ⟨rel, room⟩
  generalize hs : (n.childrenAt "modifiers")[i.val]? = opt at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hs)]
    exact (WP.spec_ok _).mpr rfl
  | @some k v present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp hs
    have size := room k rfl
    rw [List.drop_eq_getElem_cons inside, eq, List.any_cons]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [static_tag_eq, hdr.tag, Std.bind_ok]
    cases v.kind == .staticKeyword with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      step as ⟨next, move⟩
      rw [← move]
      exact marked_loop_spec all incoming ctor next
termination_by (n.childrenAt "modifiers").length - i.val
decreasing_by scalar_decr_tac

private theorem ctor_eq (t : Tag) : ctor t = ok (t.view == .«constructor») := by
  cases t <;> rfl

theorem admissible_spec (all : Complete src file) (q : Query)
    (seen : At src file q.member n) (kind : q.tag.view = n.kind) :
    admissible file q ⦃ b => b = Full.SuperCheck.admissible q.call n ⦄ := by
  simp only [admissible, Full.SuperCheck.admissible, ctor_eq, kind, Std.bind_ok]
  cases q.call with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    cases ctor : n.kind == .«constructor» with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (marked_loop_spec all seen (beq_iff_eq.mp ctor) 0#usize)
      intro b eq
      change b = n.hasModifier .staticKeyword at eq
      rw [← eq]
      cases b <;> exact (WP.spec_ok _).mpr rfl

private theorem heritage_eq (t : Tag) :
    heritage t = ok (t.view == .heritageClause) := by
  cases t <;> rfl

private theorem extends_word_eq (t : token.TokenKind) :
    extends_word (some t) = ok (specTokenKind t == .kwExtends) := by
  cases t <;> rfl

private theorem other (n : Full.Node) (ne : n.kind ≠ .heritageClause) :
    Full.extendsClause n = false := by
  obtain ⟨_, k, fs, _⟩ := n
  change k ≠ .heritageClause at ne
  cases k <;> first | contradiction | rfl

private theorem is_extends_spec (all : Complete src file) (seen : At src file h n) :
    is_extends file h ⦃ b => b = Full.extendsClause n ⦄ := by
  rw [is_extends]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [heritage_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  split
  next yes =>
    obtain ⟨s, k, fs, f⟩ := n
    change k = .heritageClause at yes
    subst k
    cases fs with
    | token word _ rest =>
      apply WP.spec_bind (site.token_spec (role := "token") (k := word) all seen rfl)
      rintro _ ⟨t, rfl, eq⟩
      rw [extends_word_eq, eq]
      exact (WP.spec_ok _).mpr rfl
  next ne => exact (WP.spec_ok _).mpr (other n ne).symm

private theorem inherits_loop_spec (all : Complete src file) (seen : At src file h n)
    (pos : (n.kind.layout.map Full.Slot.name)[3]? = some "heritageClauses") (i : Usize) :
    inherits_loop i file h ⦃ b => b =
      Full.SuperCheck.inherits ((n.childrenAt "heritageClauses").drop i.val) ⦄ := by
  rw [inherits_loop]
  apply WP.spec_bind (roles.child_room_spec (k := 3#usize) (role := "heritageClauses")
    all seen pos i)
  rintro r ⟨rel, room⟩
  generalize hs : (n.childrenAt "heritageClauses")[i.val]? = opt at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hs)]
    exact (WP.spec_ok _).mpr rfl
  | @some k v present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp hs
    have size := room k rfl
    rw [List.drop_eq_getElem_cons inside, eq, Full.SuperCheck.inherits_cons]
    apply WP.spec_bind (is_extends_spec all present)
    rintro _ rfl
    cases Full.extendsClause v with
    | true => exact signatures.has_spec (key := 69#usize) (role := "types") all present rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨next, move⟩
      rw [← move]
      exact inherits_loop_spec all seen pos next
termination_by (n.childrenAt "heritageClauses").length - i.val
decreasing_by scalar_decr_tac

theorem inherits_spec (all : Complete src file) (seen : At src file h n)
    (kind : n.kind.classLike = true) :
    inherits file h ⦃ b => b = Full.SuperCheck.inherits (n.childrenAt "heritageClauses") ⦄ := by
  have kinds : n.kind = .classDeclaration ∨ n.kind = .classExpression := by
    simpa [Full.Kind.classLike] using kind
  exact inherits_loop_spec all seen (by rcases kinds with k | k <;> rw [k] <;> rfl) 0#usize

end owner

end seedbed_typescript.check.super_check
