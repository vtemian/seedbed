import Proofs.TypeScript.Parser.FullPragmaArgument
import Proofs.TypeScript.Check.Spelling
import Spec.TypeScript.Full.PragmaEntry
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.pragma.entry

open Spec.TypeScript file_text lexeme

def Resolution.view : Resolution → Full.ResolutionMode
  | .Absent => .absent
  | .Import => .importMode
  | .Require => .requireMode
  | .Invalid => .invalid

def Reference.view : Reference → Full.ReferenceDirective
  | .NoDefaultLib => .noDefaultLib
  | .Types span mode keep => .types (specSpan span) mode.view keep
  | .Lib span keep => .lib (specSpan span) keep
  | .Path span keep => .path (specSpan span) keep
  | .Invalid => .invalid

def Amd.view : Amd → Full.AmdDirective
  | .Module value => .moduleName (specSpan value)
  | .Dependency path key => .dependency (specSpan path) (key.map specSpan)

def Pragma.view : Pragma → Full.Pragma
  | .Reference range v => .reference (specSpan range) v.view
  | .Amd range v => .amd (specSpan range) v.view

private theorem equals_spec (src : Slice U8) (item : token.Trivia)
    (v : Option text.Span) (field : String)
    (arg : v.map specSpan = Full.pragmaArgument (specSource src) (specTrivia item) field)
    (s : String) (key : Slice U8) (hk : Key key s) :
    equals src v key ⦃ b => b = Full.pragmaEquals (specSource src) (v.map specSpan) s ⦄ := by
  cases v with
  | none => rw [equals, WP.spec_ok]; rfl
  | some range =>
    obtain ⟨_, _, lo, _, hi⟩ := Full.pragmaArgument_bounds arg.symm
    change range.start.val ≤ range.stop.val at lo
    change range.stop.val < (specSource src).length at hi
    simp only [specSource, List.length_map] at hi
    unfold equals
    step as ⟨bytes, hb, _⟩
    apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 bytes key
      (by intro u v; simp [liftFun2, core.cmp.impls.PartialEqU8.ne]))
    intro b he
    have eq : specSource bytes = (specSpan range).bytes (specSource src) := by
      simp only [specSource, hb, List.slice, specSpan, Span.bytes, List.map_take, List.map_drop]
    apply Bool.eq_iff_iff.mpr
    rw [he, Slice.eq_iff]
    simp only [Full.pragmaEquals, Option.map_some, Option.any_some, beq_iff_eq, ← eq, ← hk]
    exact (List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h)).eq_iff.symm

private theorem resolution_spec (src : Slice U8) (item : token.Trivia)
    (mode : Option text.Span)
    (hm : mode.map specSpan = Full.pragmaArgument (specSource src) (specTrivia item)
      "resolution-mode") :
    resolution src mode ⦃ r => r.view = Full.resolutionMode (specSource src) (specTrivia item) ⦄ := by
  obtain ⟨empty, eb, hb⟩ := parser.file.result_of_spec
    (equals_spec src item mode _ hm "" (Array.to_slice (Std.Array.empty Std.U8)) rfl)
  obtain ⟨imports, ei, hi⟩ := parser.file.result_of_spec
    (equals_spec src item mode _ hm "import"
      (Array.to_slice (Array.make 6#usize [105#u8, 109#u8, 112#u8, 111#u8, 114#u8, 116#u8])) rfl)
  obtain ⟨requires, er, hr⟩ := parser.file.result_of_spec
    (equals_spec src item mode _ hm "require"
      (Array.to_slice (Array.make 7#usize [114#u8, 101#u8, 113#u8, 117#u8, 105#u8, 114#u8, 101#u8])) rfl)
  simp only [resolution, lift, eb, ei, er, Std.bind_ok, Full.resolutionMode, ← hm, ← hb, ← hi, ← hr]
  cases mode <;> cases empty <;> cases imports <;> cases requires <;>
    simp [Resolution.view, core.option.Option.is_none]

theorem reference_spec (src : Slice U8) (item : token.Trivia) (xs : Slice Glyph)
    (line : Line (specSource src) item xs) :
    reference src xs item.span ⦃ r =>
      r.view = Full.referenceDirective (specSource src) (specTrivia item) ⦄ := by
  obtain ⟨off, eo, ho⟩ := parser.file.result_of_spec (argument_spec line "no-default-lib"
    (Array.to_slice (Array.make 14#usize [110#u8, 111#u8, 45#u8, 100#u8, 101#u8, 102#u8, 97#u8,
      117#u8, 108#u8, 116#u8, 45#u8, 108#u8, 105#u8, 98#u8])) rfl)
  obtain ⟨skipLib, es, hs⟩ := parser.file.result_of_spec
    (equals_spec src item off _ ho "true"
      (Array.to_slice (Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8])) rfl)
  simp only [reference, lift, eo, es, Std.bind_ok, Full.referenceDirective, ← ho, ← hs]
  cases skipLib
  case true => simp [Reference.view]
  obtain ⟨preserve, ep, hp⟩ := parser.file.result_of_spec (argument_spec line "preserve"
    (Array.to_slice (Array.make 8#usize [112#u8, 114#u8, 101#u8, 115#u8, 101#u8, 114#u8, 118#u8,
      101#u8])) rfl)
  obtain ⟨keep, ek, hk⟩ := parser.file.result_of_spec
    (equals_spec src item preserve _ hp "true"
      (Array.to_slice (Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8])) rfl)
  obtain ⟨typesKey, et, ht⟩ := parser.file.result_of_spec (argument_spec line "types"
    (Array.to_slice (Array.make 5#usize [116#u8, 121#u8, 112#u8, 101#u8, 115#u8])) rfl)
  simp only [ep, ek, et, Std.bind_ok, ← hp, ← hk, ← ht, Bool.false_eq_true, ↓reduceIte]
  cases typesKey with
  | some span =>
    step with argument_spec line "resolution-mode"
      (Array.to_slice (Array.make 15#usize [114#u8, 101#u8, 115#u8, 111#u8, 108#u8, 117#u8, 116#u8,
        105#u8, 111#u8, 110#u8, 45#u8, 109#u8, 111#u8, 100#u8, 101#u8])) rfl as ⟨md, hm⟩
    step with resolution_spec src item md hm as ⟨value, eq⟩
    simp [Reference.view, eq]
  | none =>
    obtain ⟨lib, el, hl⟩ := parser.file.result_of_spec (argument_spec line "lib"
      (Array.to_slice (Array.make 3#usize [108#u8, 105#u8, 98#u8])) rfl)
    obtain ⟨path, ea, ha⟩ := parser.file.result_of_spec (argument_spec line "path"
      (Array.to_slice (Array.make 4#usize [112#u8, 97#u8, 116#u8, 104#u8])) rfl)
    simp only [el, ea, Std.bind_ok, ← hl, ← ha]
    cases lib <;> cases path <;> simp [Reference.view]

end seedbed_typescript.parser.full.pragma.entry
