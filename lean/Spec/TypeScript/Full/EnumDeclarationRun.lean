import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.EnumMemberRun
import Spec.TypeScript.Full.TypeDeclarationLead

namespace Spec.TypeScript.Full

open Initial

def enumNode (ctx : Context) (start : Nat) (id : Node) (items : Items Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .enumDeclaration (.optionalMany none (.child id (.many items .nil)))

def enumFinish (src : Read.Input) (ctx : Context) (start : Nat) (id : Node) (items : Items Node) :
    Reply Node :=
  bindReply (typeCloseRequired src ctx items.span.stop .rightBrace) fun right stop =>
    .hit (enumNode ctx start id items right.span.stop) stop {}

def enumContents (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (start : Nat) (id : Node) : Reply Node :=
  commaCollect src ctx (emptyArrayItems pos) (call .enum_member (ctx.enter .type))
    (enumFinish src ctx start id)

def enumBraces (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (lead : Token × Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftBrace)
    fun _ q => enumContents src ctx q call lead.1.span.start lead.2

def enumDeclarationReply (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply Node :=
  markReply .enum_declaration "enum" pos
    (bindReply (typeDeclarationLead src ctx pos d .kwEnum) fun lead q =>
      enumBraces src ctx q (Read.run (incremental extra) src d) lead)

variable {src : Read.Input} {ctx : Context} {call : Call Value} {pos : Nat} {extra : Rule → Bool}

private theorem enumNameLook :
    Doc.eval (owner := .enum_declaration) src.entry src.bytes call ctx pos
      (.validate (fun c t =>
        if t.kind == .eof || typeParameterName c t then none else some t.span.start)
        (.peek .normal)) =
        typeNameLook src ctx pos .kwEnum :=
  eval_typeNameLook (src := src) (keyword := .kwEnum)

theorem eval_enumMembers :
    Doc.eval src.entry src.bytes call ctx pos enumMembers =
      commaItemsTail src ctx (emptyArrayItems pos) (call .enum_member (ctx.enter .type)) := by
  rw [enumMembers, Doc.eval_within, eval_commaItemsTail (src := src) _ (Context.enter_mode ctx .type)]
  simp only [Doc.eval_ref]

private theorem cut_enumMembers :
    cutReply pos (Doc.eval src.entry src.bytes call ctx pos enumMembers) =
      commaItemsTail src ctx (emptyArrayItems pos) (call .enum_member (ctx.enter .type)) := by
  rw [eval_enumMembers (src := src)]
  exact import_cut_stable _ _ commaItemsTail_committed

private theorem close_enumMembers (start : Nat) (id : Node) :
    bindReply (commaItemsTail src ctx (emptyArrayItems pos) (call .enum_member (ctx.enter .type)))
      (fun items q => bindReply (typeCloseRequired src ctx q .rightBrace) fun right stop =>
        .hit (enumNode ctx start id items right.span.stop) stop {}) =
      enumContents src ctx pos call start id := by
  rw [enumContents, commaCollect]
  cases hit : commaItemsTail src ctx (emptyArrayItems pos) (call .enum_member (ctx.enter .type)) with
  | fail => rfl
  | hit items q tr =>
    simp only [import_bind_hit, enumFinish, commaItemsTail_span hit]

theorem eval_enumDeclaration (d : Nat) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos enumDeclaration =
      enumDeclarationReply src ctx pos d extra := by
  have same : Read.run (incremental extra) src d .identifier_reference =
      Read.run grammar src d .identifier_reference := Read.incremental_available rfl
  rw [enumDeclaration, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Form.delimited, Doc.eval_seq, Doc.eval_map,
    eval_importWord (src := src) (show TokenKind.kwEnum ≠ .eof by decide), enumNameLook, Doc.eval_cut, Doc.eval_ref, same,
    eval_importRequired (src := src) (show TokenKind.leftBrace ≠ .eof by decide),
    eval_importRequired (src := src) (show TokenKind.rightBrace ≠ .eof by decide),
    import_cut_required, cut_enumMembers, Enclosed.span, bindReply_assoc, bindReply_pure,
    enumDeclarationReply, typeDeclarationLead, enumBraces]
  simp only [← close_enumMembers, enumNode]

theorem run_incremental_enum_declaration (d : Nat) (on : extra .enum_declaration = true) :
    Read.run (incremental extra) src (d + 1) .enum_declaration ctx pos =
      enumDeclarationReply src ctx pos d extra := by
  rw [Read.incremental_step (body := enumDeclaration) on rfl (by decide), Read.eval]
  exact eval_enumDeclaration (src := src) d

end Spec.TypeScript.Full
