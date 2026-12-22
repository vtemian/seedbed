import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TypeLiteralExamples

private def parseType (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 70 .type (.root .ts) 0

example : (match parseType " { x: {}; y\nz }" with
    | .hit (.mk span .typeLiteral (.many members .nil) _) 15 tr =>
      span == ⟨1, 15⟩ && members.span == ⟨2, 13⟩ &&
      members.values.map Node.span == [⟨3, 9⟩, ⟨10, 11⟩, ⟨12, 13⟩] &&
      tr.marks.filter (fun m => m.rule == .type_member_list) ==
        [⟨.type_member_list, "list", 2, 13⟩, ⟨.type_member_list, "list", 7, 7⟩] &&
      tr.marks.contains ⟨.primary_type, "object", 5, 8⟩ &&
      tr.marks.contains ⟨.automatic_semicolon, "line_break", 11, 11⟩ &&
      tr.marks.contains ⟨.automatic_semicolon, "close_brace", 13, 13⟩
    | _ => false) = true := by decide +kernel

example : (match parseType "{x:T y:U}", parseType "{x:T;", parseType "{#p:T}" with
    | .fail (.syntaxError 5), .fail (.syntaxError 5), .fail (.syntaxError 1) => true
    | _, _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.TypeLiteralExamples
