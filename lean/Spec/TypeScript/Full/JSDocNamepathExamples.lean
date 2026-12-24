import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.JSDocNamepathExamples

private def parse (text : String) : Initial.Reply Node :=
  Initial.run grammar (Spec.Lexical.utf8_text text) 50 .jsdoc_parameter_type (.root .ts) 0

example : (match parse " /*π*/ module:pkg.T,U" with
    | .hit n 20 tr =>
      n.kind == .jSDocNamepathType && n.span == ⟨8, 20⟩ && n.children.isEmpty &&
      tr.tokens.map Token.goal == [.jsdocNamepath] &&
      tr.marks == [⟨.jsdoc_parameter_type, "namepath", 0, 20⟩, ⟨.jsdoc_namepath_type, "module", 0, 20⟩]
    | _ => false) = true := by decide +kernel

example : (match parse "module /*π*/ ,", parse "module='x',", parse "module:pkg.T),U" with
    | .hit a 6 _, .hit b 10 _, .hit c 13 _ =>
      [a, b, c].all (·.kind == .jSDocNamepathType)
    | _, _, _ => false) = true := by decide +kernel

example : (match parse "m\\u006fdule:pkg,", parse "module:x\\u{30,", parse "module:pkg  /*" with
    | .fail (.syntaxError 0), .fail (.lexical ⟨.unterminatedUnicodeEscape, 13⟩),
      .fail (.syntaxError 10) => true
    | _, _, _ => false) = true := by decide +kernel

example : [" ", "\t", "\x0b", "\x0c"].all (fun sep =>
    match parse ("module:pkg" ++ sep ++ ",U") with
    | .fail (.syntaxError 10) => true
    | _ => false) := by decide +kernel

end Spec.TypeScript.Full.JSDocNamepathExamples
