import Proofs.TypeScript.Parser.Meaning
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser.DecodeExamples

open Spec.TypeScript

private def src : Source := "F<A,number,>".toList.map Char.toNat
private def typeName : Initial.Node := .mk ⟨0, 1⟩ .identifier
private def arg : Initial.Node :=
  .mk ⟨2, 3⟩ (.typeReference (.mk ⟨2, 3⟩ .identifier) none)
private def num : Initial.Node := .mk ⟨4, 10⟩ .numberKeyword
private def table : Table := [some typeName, some num, some arg]

private def args : tree.Items :=
  ⟨⟨2#usize, 11#usize⟩, .from [2#usize, 1#usize] (by scalar_tac), true⟩

private def parent : tree.Node :=
  ⟨⟨0#usize, 12#usize⟩, .TypeReference 0#usize (some args)⟩

example : decodeNode src table parent =
    some (.mk ⟨0, 12⟩ (.typeReference typeName (some ⟨⟨2, 11⟩, [arg, num], true⟩))) := by
  rfl

example : decodeKind src table (.TypeReference 0#usize none) =
    some (.typeReference typeName none) := by rfl

example : decodeNode src [some typeName, none, some arg] parent = none := by rfl

example : decodeKind src table (.Parameter 0#usize (some 3#usize)) = none := by rfl

example : decodeItems src table { args with span := ⟨11#usize, 2#usize⟩ } = none := by
  rfl

example : decodeNode src table { parent with span := ⟨0#usize, 13#usize⟩ } = none := by
  rfl

private def nodes : List tree.Node :=
  [⟨⟨2#usize, 3#usize⟩, .TypeParameter 1#usize⟩,
   ⟨⟨2#usize, 3#usize⟩, .Identifier⟩,
   ⟨⟨2#usize, 3#usize⟩, .TypeReference 1#usize none⟩,
   ⟨⟨2#usize, 3#usize⟩, .TypeParameter 3#usize⟩]

example : decode src nodes =
    [none, some (.mk ⟨2, 3⟩ .identifier), some arg, none] := by rfl

end seedbed_typescript.parser.DecodeExamples
