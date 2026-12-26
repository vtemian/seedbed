import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullChoiceReservedTypeNameMarks
import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckGenericSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.reserved_type_name

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

abbrev Found := Reports Full.ChoiceReservedTypeName.group

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem decoded_spec {info : Header} (hdr : HeaderRel info n) (bytes : Slice U8) :
    decoded bytes info ⦃ r => check_keys.Valid bytes r (n.decodedName (specSource bytes)) ⦄ := by
  simp only [decoded, signatures.identifier_tag_eq, hdr.tag, Std.bind_ok, Full.Node.decodedName]
  cases n.kind == .identifier with
  | false => exact (WP.spec_ok _).mpr (check_keys.Valid.none)
  | true =>
    rw [← hdr.span]
    exact check_keys.read_spec bytes info.span .Scalar

private theorem or_eq (b c : Bool) :
    (if b then ok true else ok c) = ok (b || c) := by
  cases b <;> rfl

private theorem word_eq {k : check_keys.Key} {xs : List Nat} (valid : k.Reads src xs)
    (text : Slice U8) :
    check_keys.word src k text = ok (xs == specSource text) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (check_keys.word_spec valid text)
  exact eq

theorem reserved_eq {r : Option check_keys.Key} {xs : Option (List Nat)}
    (valid : check_keys.Valid src r xs) :
    reserved src r = ok (xs.any Full.Generics.reserved) := by
  cases valid with
  | none => rfl
  | some h =>
    simp only [reserved, lift, word_eq h, Std.bind_ok, or_eq, ANY, UNKNOWN, NEVER, NUMBER, BIGINT,
      BOOLEAN, STRING, SYMBOL, VOID, OBJECT, UNDEFINED, Option.any, Full.Generics.reserved,
      List.any_cons, List.any_nil, Bool.or_false]
    rfl

def Target.label : Target → Alternative .reserved_type_name
  | .Class => ⟨"class", by decide⟩
  | .Enum => ⟨"enum", by decide⟩
  | .Interface => ⟨"interface", by decide⟩
  | .Alias => ⟨"alias", by decide⟩

private def result (env : Full.CheckEnv) (n : Full.Node) (owner : Target) :
    Option (Alternative .reserved_type_name × Span) := do
  let key ← n.atRole "name"
  guard (Full.reservedTypeName env.src key)
  return (owner.label, key.span)

private theorem classify {tag : Tag} (ht : tag.view = n.kind)
    (env : Full.CheckEnv) (path : List Full.Ancestor) :
    ∃ choice, target tag = ok choice ∧
      Full.reservedDeclaration env ⟨n, path⟩ = choice.bind (result env n) := by
  simp only [Full.reservedDeclaration, ← ht]
  cases tag <;> simp only [target, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨_, rfl, rfl⟩

theorem check_reserved_type_name_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (_path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_reserved_type_name src x h info s ⦃ r => Found r
      (Full.ChoiceReservedTypeName.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.reservedDeclaration env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_reserved_type_name]
  obtain ⟨opt, htarget, eq⟩ := classify hdr.tag env (Full.CheckCursor.path fs)
  simp only [eq, htarget, Std.bind_ok]
  cases opt with
  | none => exact (WP.spec_ok _).mpr .none
  | some owner =>
    simp only [Option.bind_eq_bind, Option.bind_some, result, bytes]
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
    intro got found
    generalize n.atRole "name" = key at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some info v hdr =>
      apply WP.spec_bind (decoded_spec hdr src)
      intro value valid
      simp only [reserved_eq valid, Option.bind_some, Full.Generics.reserved_eq, Std.bind_ok]
      by_cases hit : (v.decodedName (specSource src)).any Full.Generics.reserved = true
      · simp only [hit, ↓reduceIte]
        cases owner with
        | Class => exact method_check.report_spec (marks.emit_class_spec info.span _ hdr.span)
        | Enum => exact method_check.report_spec (marks.emit_enum_spec info.span _ hdr.span)
        | Interface => exact method_check.report_spec (marks.emit_interface_spec info.span _ hdr.span)
        | Alias => exact method_check.report_spec (marks.emit_alias_spec info.span _ hdr.span)
      · simp only [hit, Bool.false_eq_true, ↓reduceIte]
        exact (WP.spec_ok _).mpr .none

theorem check_reserved_type_name_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_reserved_type_name src x h info s ⦃ r => Found r
      (Full.ChoiceReservedTypeName.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_reserved_type_name_ready (complete_file valid) incoming hdr path f.env rfl

end seedbed_typescript.check.reserved_type_name
