import Proofs.TypeScript.Check.FullContainer
import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.FullSite
import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckMetaRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.meta

open Spec.TypeScript
open parser.full check_stack check_view source_file
open Full.MetaCheck (evaluate)

def Hits.view (hits : Hits) : Full.MetaCheck.Result :=
  ⟨hits.wrong.map specSpan, hits.missing_call.map specSpan, hits.new_target.map specSpan⟩

private theorem call_eq (t : Tag) : call t = ok (t.view == .callExpression) := by
  cases t <;> rfl

theorem called_spec {src : Source} {file : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}
    (all : Complete src file) (path : (projection src file).Path s fs) :
    called file s ⦃ r => r = Full.MetaCheck.called (Full.CheckCursor.path fs) ⦄ := by
  rw [called, Full.MetaCheck.called]
  apply WP.spec_bind (path.ancestor 0#usize)
  intro got seen
  change (projection src file).Parent got (Full.CheckCursor.path fs)[0]? at seen
  rw [← List.head?_eq_getElem?] at seen
  generalize (Full.CheckCursor.path fs).head? = parent at seen ⊢
  cases seen with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some frame owner label present key =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [call_eq, hdr.tag, site.role_eq key 10#usize "expression" rfl, Std.bind_ok, Option.any]
    cases owner.kind == .callExpression <;> exact (WP.spec_ok _).mpr rfl

private theorem permitted_eq (t : Option Tag) :
    permitted t = ok (Full.MetaCheck.permitted (t.map Tag.view)) := by
  cases t with
  | none => rfl
  | some t => cases t <;> rfl

private theorem identifier_eq (tag : Tag) : identifier tag = ok (tag.view == .identifier) := by
  cases tag <;> rfl

private theorem target_spec (src : Slice U8) {info : Header} {key : Full.Node}
    (hdr : HeaderRel info key) :
    target src info ⦃ r => r = key.identifierIs (specSource src) "target" ⦄ := by
  rw [target, identifier_eq, hdr.tag, Std.bind_ok, Full.Node.identifierIs]
  cases key.kind == .identifier with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    rw [← hdr.span]
    let word := Array.to_slice (Array.make 6#usize [116#u8, 97#u8, 114#u8, 103#u8, 101#u8, 116#u8])
    have text : specSource word = Initial.ascii "target" := by rfl
    rw [← text]
    simp only [↓reduceIte, lift, Std.bind_ok, Bool.true_and]
    exact check_keys.spells_spec src info.span .Scalar word

variable {src : Slice U8} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}
    {info : Header} {key : Full.Node}

theorem new_name_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs)
    (span : text.Span) (hdr : HeaderRel info key) :
    new_name src x s span info ⦃ r => r.view =
      evaluate (specSource src) (specSpan span) .kwNew key (Full.CheckCursor.path fs) ⦄ := by
  rw [new_name, evaluate]
  apply WP.spec_bind (target_spec src hdr)
  rintro _ rfl
  cases key.identifierIs (specSource src) "target" with
  | false =>
    rw [← hdr.span]
    exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (container.nearest_spec all path false 0#usize)
    intro k eq
    rw [show (0#usize).val = 0 from rfl, List.drop_zero] at eq
    simp only [permitted_eq, eq, Std.bind_ok]
    cases Full.MetaCheck.permitted (Full.nearestContainer false 0 (Full.CheckCursor.path fs)) <;>
      exact (WP.spec_ok _).mpr rfl

theorem import_name_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs)
    (span : text.Span) (hdr : HeaderRel info key) :
    import_name src x s span info ⦃ r => r.view =
      evaluate (specSource src) (specSpan span) .kwImport key (Full.CheckCursor.path fs) ⦄ := by
  simp only [import_name, signatures.identifier_eq src hdr .Meta "meta" rfl,
    signatures.identifier_eq src hdr .Defer "defer" rfl, Std.bind_ok, evaluate]
  cases key.identifierIs (specSource src) "defer" with
  | false =>
    rw [← hdr.span]
    cases key.identifierIs (specSource src) "meta" <;> exact (WP.spec_ok _).mpr rfl
  | true =>
    cases key.identifierIs (specSource src) "meta" <;>
      apply WP.spec_bind (called_spec all path) <;> rintro _ rfl <;>
        cases Full.MetaCheck.called (Full.CheckCursor.path fs) <;> exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.meta
