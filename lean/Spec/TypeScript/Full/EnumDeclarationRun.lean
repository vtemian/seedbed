import Spec.TypeScript.Full.EnumMemberRun
import Spec.TypeScript.Full.TypeDeclarationLead

namespace Spec.TypeScript.Full

open Initial

def enumNode (ctx : Context) (start : Nat) (id : Node) (items : Items Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨start, stop⟩ .enumDeclaration (.optionalMany none (.child id (.many items .nil)))

def enumFinish (src : Source) (ctx : Context) (start : Nat) (id : Node) (items : Items Node) :
    Reply Node :=
  bindReply (typeCloseRequired src ctx items.span.stop .rightBrace) fun right stop =>
    .hit (enumNode ctx start id items right.span.stop) stop {}

def enumContents (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (start : Nat) (id : Node) : Reply Node :=
  commaCollect src ctx (emptyArrayItems pos) (call .enum_member (ctx.enter .type))
    (enumFinish src ctx start id)

def enumBraces (src : Source) (ctx : Context) (pos : Nat) (call : Call Value)
    (lead : Token × Node) : Reply Node :=
  bindReply (typeCloseRequired src ctx pos .leftBrace)
    fun _ q => enumContents src ctx q call lead.1.span.start lead.2

def enumDeclarationReply (src : Source) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply Node :=
  markReply .enum_declaration "enum" pos
    (bindReply (typeDeclarationLead src ctx pos d .kwEnum) fun lead q =>
      enumBraces src ctx q (run (incremental extra) src d) lead)

variable {src : Source} {ctx : Context} {call : Call Value} {pos : Nat} {extra : Rule → Bool}

private theorem enumNameLook :
    eval (owner := .enum_declaration) src call ctx pos
      (.validate (fun c t =>
        if t.kind == .eof || typeParameterName c t then none else some t.span.start)
        (.peek .normal)) =
        typeNameLook src ctx pos .kwEnum :=
  eval_typeNameLook (keyword := .kwEnum)

theorem eval_enumMembers :
    eval src call ctx pos enumMembers =
      commaItemsTail src ctx (emptyArrayItems pos) (call .enum_member (ctx.enter .type)) := by
  rw [enumMembers, eval_within, eval_commaItemsTail _ (Context.enter_mode ctx .type)]
  simp only [eval_ref]

private theorem cut_enumMembers :
    cutReply pos (eval src call ctx pos enumMembers) =
      commaItemsTail src ctx (emptyArrayItems pos) (call .enum_member (ctx.enter .type)) := by
  rw [eval_enumMembers]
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
    eval src (run (incremental extra) src d) ctx pos enumDeclaration =
      enumDeclarationReply src ctx pos d extra := by
  have same : run (incremental extra) src d .identifier_reference =
      run grammar src d .identifier_reference := incremental_available rfl
  rw [enumDeclaration, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, Form.delimited, eval_seq, eval_map,
    eval_importWord (show TokenKind.kwEnum ≠ .eof by decide), enumNameLook, eval_cut, eval_ref, same,
    eval_importRequired (show TokenKind.leftBrace ≠ .eof by decide),
    eval_importRequired (show TokenKind.rightBrace ≠ .eof by decide),
    import_cut_required, cut_enumMembers, Enclosed.span, bindReply_assoc, bindReply_pure,
    enumDeclarationReply, typeDeclarationLead, enumBraces]
  simp only [← close_enumMembers, enumNode]

theorem run_incremental_enum_declaration (d : Nat) (on : extra .enum_declaration = true) :
    run (incremental extra) src (d + 1) .enum_declaration ctx pos =
      enumDeclarationReply src ctx pos d extra := by
  rw [run, incremental_step (body := enumDeclaration) on rfl]
  exact eval_enumDeclaration d

end Spec.TypeScript.Full
