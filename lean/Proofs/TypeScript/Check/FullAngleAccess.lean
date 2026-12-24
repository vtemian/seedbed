import Proofs.TypeScript.Check.FullChoiceAccessorCheckBody
import Proofs.TypeScript.Check.FullTupleMember
import Spec.TypeScript.Full.CheckAngleSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.angle_list

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

def Route.view : Route → Full.Angles.Route
  | .Plain => .plain
  | .Applied => .applied
  | .Call => .call
  | .Tagged => .tagged
  | .Skip => .skip

private theorem route_spec (tag : Tag) :
    route tag ⦃ r => r.view = Full.Angles.route tag.view ⦄ := by
  cases tag <;> simp only [route, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

private theorem import_token_eq (k : token.TokenKind) :
    import_token k = ok (specTokenKind k == .kwImport) := by
  cases k <;> rfl

private theorem import_tag_eq (tag : Tag) :
    import_tag tag = ok (tag.view == .importKeyword) := by
  cases tag <;> rfl

private theorem meta_tag_eq (tag : Tag) :
    meta_tag tag = ok (tag.view == .metaProperty) := by
  cases tag <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem meta_allowed_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (on : n.kind = .metaProperty) :
    meta_allowed src x h ⦃ r => r = Full.Angles.callable (specSource src) n ⦄ := by
  obtain ⟨span, kind, fields, flags⟩ := n
  change kind = .metaProperty at on
  subst kind
  cases fields with
  | token k hk rest =>
    cases rest with
    | child key rest =>
      cases rest
      rw [meta_allowed]
      apply WP.spec_bind (all.fields incoming 0#usize)
      intro entry relation
      change Read (specSource src) x entry (some ⟨"keywordToken", .token (some k)⟩) at relation
      cases relation with
      | cell _ val =>
        obtain ⟨word, eq, token⟩ := tuple.token_value val
        simp only [eq, import_token_eq, token, Std.bind_ok]
        have alternatives : k = .kwNew ∨ k = .kwImport := by simpa using hk
        rcases alternatives with rfl | rfl
        · exact (WP.spec_ok _).mpr rfl
        · apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
          intro opt got
          change roles.Viewed opt (some key) at got
          cases got with
          | some hdr =>
            simp only [identifier_eq src hdr .Defer "defer" rfl, Std.bind_ok]
            exact (WP.spec_ok _).mpr rfl

private theorem callable_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) :
    callable src x h ⦃ r => r = Full.Angles.callable (specSource src) n ⦄ := by
  rw [callable]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [meta_tag_eq, import_tag_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  split
  next on => exact meta_allowed_spec all incoming on
  next off =>
    rw [Full.Angles.call_kind _ _ off]
    exact (WP.spec_ok _).mpr rfl

theorem arguments_spec {info : Header} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (hdr : HeaderRel info n) :
    arguments src x h info ⦃ r => r = Full.checksArguments (specSource src) n ⦄ := by
  rw [arguments, Full.Angles.arguments_eq]
  apply WP.spec_bind (route_spec info.tag)
  intro got eq
  rw [hdr.tag] at eq
  rw [← eq]
  cases got with
  | Plain => exact (WP.spec_ok _).mpr rfl
  | Skip => exact (WP.spec_ok _).mpr rfl
  | Applied =>
    apply WP.spec_bind (roles.read_spec (key := 10#usize) (role := "expression") all incoming rfl)
    intro result found
    generalize n.atRole "expression" = expr at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some key =>
      simp only [import_tag_eq, key.tag, Std.bind_ok]
      exact (WP.spec_ok _).mpr rfl
  | Call =>
    apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all incoming rfl)
    intro result found
    generalize n.atRole "expression" = expr at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some present => exact callable_spec all present
  | Tagged =>
    have flag : info.flags.optional_chain = n.flags.optionalChain :=
      congrArg Full.Flags.optionalChain hdr.flags
    rw [flag]
    cases n.flags.optionalChain with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      apply WP.spec_bind (has_spec (key := 11#usize) (role := "questionDotToken") all incoming rfl)
      rintro _ rfl
      exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.angle_list
