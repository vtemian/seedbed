import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.ModifierExamples

private def read (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 1 .modifier (.root .ts) 0

private def matchesToken (kind : Kind) (stop : Nat) (text : String) : Bool :=
  match read text with
  | .hit n p tr => n.kind == kind && p == stop && n.span == ⟨0, stop⟩ &&
      tr.tokens.map Token.span == [n.span] && tr.marks.map Initial.Mark.stop == [stop]
  | _ => false

private def absent (text : String) : Bool :=
  match read text with
  | .fail .miss => true
  | _ => false

example : ["out T", "out #x", "out ...", "out 1n", "out 'key'", "out /* */ [x]"].all
    (matchesToken .outKeyword 3) = true := by decide +kernel

example : ["out", "out>", "out\nx", "out /*\n*/ x", "out()", "o\\u0075t>", "const\nT"].all
    absent = true := by decide +kernel

example : matchesToken .staticKeyword 6 "static\nT" = true := by decide +kernel

private def readType (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 1 .modifier
    ((Initial.Context.root .ts).enter .typeParameterModifiers) 0

example : ["const enum", "const\nenum"].all (matchesToken .constKeyword 5) && absent "const x" := by
  decide +kernel

example : (match readType "const x", readType "const\nenum" with
    | .hit n 5 tr, .fail .miss => n.kind == .constKeyword && tr.tokens.map Token.kind == [.kwConst]
    | _, _ => false) = true := by decide +kernel

example : (match read "c\\u006fnst x", readType "c\\u006fnst x" with
    | .fail .miss, .fail (.syntaxError 0) => true
    | _, _ => false) = true := by decide +kernel

example : (match read " c\\u006fnst\nenum", readType " c\\u006fnst\nenum" with
    | .fail (.syntaxError 1), .fail .miss => true
    | _, _ => false) = true := by decide +kernel

example : ["export default async function", "export default abstract class", "export type T",
    "export @d", "export\ninterface"].all (matchesToken .exportKeyword 6) = true := by decide +kernel

example : ["export as", "export *", "export {", "export type {", "export default T",
    "default async\nfunction", "default abstract\nclass"].all absent = true := by decide +kernel

end Spec.TypeScript.Full.ModifierExamples
