import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.MappedPartsExamples

private def ro (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 20 .readonly_modifier (.root .ts) 0

private def opt (text : String) : Initial.Reply Node :=
  Initial.run grammar (Initial.ascii text) 20 .optional_modifier (.root .tsx) 0

example : (match ro "readonly", opt "?" with
    | .hit r 8 a, .hit q 1 b =>
      r.kind == .readonlyKeyword && a.marks == [⟨.readonly_modifier, "readonly", 0, 8⟩] &&
      q.kind == .questionToken && b.marks == [⟨.optional_modifier, "question", 0, 1⟩]
    | _, _ => false) = true := by decide +kernel

example : [(" +", "plus", Kind.plusToken), (" -", "minus", Kind.minusToken)].all
    (fun (sign, label, kind) =>
      match ro (sign ++ " readonly"), opt (sign ++ " ?") with
      | .hit r 11 a, .hit q 4 b =>
        r.kind == kind && r.span == ⟨1, 2⟩ && a.marks == [⟨.readonly_modifier, label, 0, 11⟩] &&
        q.kind == kind && q.span == ⟨1, 2⟩ && b.marks == [⟨.optional_modifier, label, 0, 4⟩]
      | _, _ => false) := by decide +kernel

example : (match ro "- /* */ [", opt "+  :" with
    | .fail (.syntaxError 8), .fail (.syntaxError 3) => true
    | _, _ => false) = true := by decide +kernel

private def binder := Initial.run grammar (Initial.ascii "K in T as U]") 40

example : (match binder .mapped_type_parameter (.root .ts) 0, binder .remap (.root .ts) 6 with
    | .hit p 6 a, .hit u 11 b =>
      p.kind == .typeParameter && p.children.map Node.kind == [.identifier, .typeReference] &&
      a.marks.take 1 == [⟨.mapped_type_parameter, "in", 0, 6⟩] &&
      u.span == ⟨10, 11⟩ && b.marks.take 1 == [⟨.remap, "as", 6, 11⟩]
    | _, _ => false) = true := by decide +kernel

end Spec.TypeScript.Full.MappedPartsExamples
