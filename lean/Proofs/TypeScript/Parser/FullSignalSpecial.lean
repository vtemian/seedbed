import Proofs.TypeScript.Parser.FullSignalAtoms
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

def external (a : Bool) (x : Flow) : Row := pureRow (freeze x) a .External true false

def importAlias (a : Bool) (x : Flow) (r : Row) : Row :=
  pureRow (freeze (x.combine r.useChild)) a .Exportable true false (decide (r.tag.view = .external))

theorem module_reference (t : Table) (i : NodeId) (a : Bool) :
    module_row t (.ExternalModuleReference i) a = ok (external a (lookup t i).useChild) := by
  rw [module_row, at_child, Std.bind_ok, blocked_eq, Std.bind_ok]
  rfl

theorem module_alias (t : Table) (i j : NodeId) (a typed : Bool) :
    module_row t (.ImportEqualsDeclaration i typed j) a =
      ok (importAlias a (lookup t i).useChild (lookup t j)) := by
  simp only [module_row, get_eq, at_child, child_eq, join_eq, declaration_eq, Std.bind_ok]
  generalize lookup t j = r
  cases r with | mk _ _ label _ _ _ _ => cases label <;> simp only [Std.bind_ok] <;> rfl

def readAccess (t : Table) (q : Option NodeId) : Access → Flow
  | .Call types args => (maybe t Row.useChild q).combine
      ((optBundle t types).combine (bundle t args))
  | .Tagged types tag => (maybe t Row.useChild q).combine
      ((optBundle t types).combine (lookup t tag).useChild)
  | .Element i => (maybe t Row.useChild q).combine (lookup t i).useChild
  | .Property i => (maybe t Row.useChild q).combine (lookup t i).useName
  | .NonNull => .zero

theorem access_eq (t : Table) (q : Option NodeId) (part : Access) :
    access t q part = ok (readAccess t q part) := by
  cases part <;> simp only [access, readAccess, at_optional_items, at_optional, at_items,
    at_child, at_name, empty_eq, join_eq, Std.bind_ok]

theorem binding_single (t : Table) (src : Slice U8) (span : text.Span) (ctx : Context) (i : NodeId) :
    binding t src ⟨span, ctx, .SingleParameter i⟩ =
      ok (paramRow ctx.await_context .zero (lookup t i).useName
        (!decide ((lookup t i).tag.view = .thisName))) := by
  simp only [binding, get_eq, masked_eq, empty_eq, Std.bind_ok, parameter_eq]
  generalize lookup t i = r
  cases r with | mk _ _ label _ _ _ _ => cases label <;> simp only [Std.bind_ok] <;> rfl

theorem binding_param (t : Table) (src : Slice U8) (span : text.Span) (ctx : Context)
    (mods : Option Items) (d : Option NodeId) (i : NodeId) (q ty init : Option NodeId) :
    binding t src ⟨span, ctx, .Parameter mods d i q ty init⟩ =
      ok (paramRow ctx.await_context (optBundle t mods)
        ((maybe t Row.useChild d).combine ((lookup t i).useName.combine
          ((maybe t Row.useChild q).combine
            ((maybe t Row.useChild ty).combine (maybe t Row.useChild init)))))
        (!decide ((lookup t i).tag.view = .thisName))) := by
  simp only [binding, get_eq, masked_eq, at_optional, at_optional_items, join_eq,
    Std.bind_ok, parameter_eq]
  generalize lookup t i = r
  cases r with | mk _ _ label _ _ _ _ => cases label <;> simp only [Std.bind_ok] <;> rfl

theorem binding_this (t : Table) (src : Slice U8) (span : text.Span) (ctx : Context)
    (stop : Usize) (ty : Option NodeId) :
    binding t src ⟨span, ctx, .ThisParameter stop ty⟩ =
      ok (paramRow ctx.await_context .zero (maybe t Row.useChild ty)
        (!(replayName (specSource src) span.start.val stop.val == some (Initial.ascii "this")))) := by
  simp only [binding, spells_eq, empty_eq, at_optional, Std.bind_ok, Word.text, parameter_eq]
  cases replayName (specSource src) span.start.val stop.val == some (Initial.ascii "this") <;> rfl

def docAccepts (t : Table) (key : Option NodeId) : Bool :=
  !key.any (fun i => decide ((lookup t i).tag.view = .thisName))

theorem binding_doc (t : Table) (src : Slice U8) (span : text.Span) (ctx : Context)
    (key : Option NodeId) (ty : NodeId) :
    binding t src ⟨span, ctx, .JsDocParameter key ty⟩ =
      ok (paramRow ctx.await_context .zero
        ((maybe t Row.useName key).combine (lookup t ty).useChild) (docAccepts t key)) := by
  cases key with
  | none =>
    simp only [binding, at_optional_name, at_child, empty_eq, join_eq, Std.bind_ok, parameter_eq]; rfl
  | some i =>
    simp only [binding, get_eq, at_optional_name, at_child, empty_eq, join_eq,
      Std.bind_ok, parameter_eq, docAccepts]
    simp only [Option.any_some]
    generalize lookup t i = r
    cases r with | mk _ _ label _ _ _ _ => cases label <;> simp only [Std.bind_ok] <;> rfl

theorem binding_modified (t : Table) (src : Slice U8) (span : text.Span) (ctx : Context)
    (mods : Items) (i : NodeId) :
    binding t src ⟨span, ctx, .ModifiedParameter mods i⟩ =
      ok (paramRow ctx.await_context (bundle t mods) (lookup t i).tail (lookup t i).accepts) := by
  simp only [binding, get_eq, at_items, Std.bind_ok, parameter_eq]

end seedbed_typescript.parser.full.file_module
