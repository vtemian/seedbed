import Spec.TypeScript.Full.TypeAliasBodyRun
import Spec.TypeScript.Full.TypeDeclarationLead
import Spec.TypeScript.Full.StatementStopRun

namespace Spec.TypeScript.Full

open Initial

def aliasNode (ctx : Context) (lead : Token × Node) (ps : Option Delimited) (ty : Node)
    (stop : Nat) : Node :=
  Node.inContext ctx ⟨lead.1.span.start, stop⟩ .typeAliasDeclaration
    (.optionalMany none (.child lead.2 (.optionalMany (ps.map Delimited.items) (.child ty .nil))))

def aliasFinish (src : Source) (ctx : Context) (pos d : Nat) (lead : Token × Node)
    (ps : Option Delimited) (ty : Node) : Reply Node :=
  bindReply (checkedStopReply src ctx pos d) fun stop q => .hit (aliasNode ctx lead ps ty stop) q {}

def aliasRight (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (lead : Token × Node) (ps : Option Delimited) : Reply Node :=
  bindReply (cutReply pos (run (incremental extra) src d .type_alias_body ctx pos)) fun ty stop =>
    aliasFinish src ctx stop d lead ps ty

def aliasEqual (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (lead : Token × Node) (ps : Option Delimited) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .equal) fun _ q => aliasRight src ctx q d extra lead ps

def aliasParameters (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool)
    (lead : Token × Node) : Reply Node :=
  bindReply (optReply pos (run (incremental extra) src d .type_parameters ctx pos)) fun ps q =>
    aliasEqual src ctx q d extra lead ps

def typeAliasDeclarationReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply Node :=
  markReply .type_alias_declaration "alias" pos
    (bindReply (typeDeclarationLead src ctx pos d .kwType) fun lead q =>
      aliasParameters src ctx q d extra lead)

variable {src : Source} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_typeAliasDeclaration (d : Nat) :
    eval src (run (incremental extra) src d) ctx pos typeAliasDeclaration =
      typeAliasDeclarationReply src ctx pos d extra := by
  rw [typeAliasDeclaration, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_typeDeclarationHead d (show TokenKind.kwType ≠ .eof by decide),
    eval_importRequired (show TokenKind.equal ≠ .eof by decide), eval_cut, eval_ref,
    eval_incremental_checkedStop, typeAliasDeclarationReply, aliasParameters, aliasEqual,
    aliasRight, aliasFinish, aliasNode, bindReply_assoc, bindReply_pure]

theorem run_incremental_type_alias_declaration (d : Nat) (on : extra .type_alias_declaration = true) :
    run (incremental extra) src (d + 1) .type_alias_declaration ctx pos =
      typeAliasDeclarationReply src ctx pos d extra := by
  rw [run, incremental_step (body := typeAliasDeclaration) on rfl]
  exact eval_typeAliasDeclaration d

end Spec.TypeScript.Full
