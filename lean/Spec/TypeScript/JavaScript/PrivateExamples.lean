import Spec.TypeScript.JavaScript.FlowExamples

namespace Spec.TypeScript.JavaScript.PrivateExamples

open FlowExamples

private def reserved (start stop : Nat) : ModuleExamples.Outcome :=
  .violation .private_check "constructor" ⟨start, stop⟩ 39

private def outside (start stop : Nat) : ModuleExamples.Outcome :=
  .violation .private_check "outside_class" ⟨start, stop⟩ 40

private def misplaced (start stop : Nat) : ModuleExamples.Outcome :=
  .violation .private_check "position" ⟨start, stop⟩ 41

example : outcome "class C{#constructor;}" = reserved 8 20 := by decide +kernel
example : outcome "class C{#\\u0063onstructor;}" .cjs = reserved 8 25 := by decide +kernel
example : outcome "o.#constructor" = reserved 2 14 := by decide +kernel
example : outcome "({#constructor:1})" .mjs = reserved 2 14 := by decide +kernel
example : outcome "o?.#x" = outside 3 5 := by decide +kernel
example : outcome "o.#x;class C{#constructor;}" = outside 2 4 := by decide +kernel
example : outcome "#x in o" .mjs = outside 0 2 := by decide +kernel
example : outcome "<A>{o?.#π}</A>" .jsx = outside 7 10 := by decide +kernel
example : outcome "class C{#x;m(){return #x;}}" = misplaced 22 24 := by decide +kernel
example : outcome "class C{#x;m(){return o[#x]}}" .jsx = misplaced 24 26 := by decide +kernel
example : outcome "class C{#x;m(){return (#x) in o}}" = misplaced 23 25 := by decide +kernel
example : outcome "({#x:1})" = .violation .object_check "private_name" ⟨2, 4⟩ 63 := by decide +kernel
example : outcome "delete o?.#x" .mjs =
    .violation .operator_check "delete_private" ⟨7, 12⟩ 35 := by decide +kernel
example : outcome "o.#x;}" = .error (.syntaxError 5) := by decide +kernel

example : accepted "class C{#x;m(o){return #x in o}}" = true := by decide +kernel
example : accepted "class C{m(o){return o?.#x} #\\u0078}" .mjs = true := by decide +kernel
example : accepted "class C{#x;m(o){return ({[#x in o]:o?.#x,...o.#x})}}" = true := by decide +kernel
example : accepted "class C{#x;m(o){return <A p={#x in o}>{o?.#x}</A>}}" .jsx =
    true := by decide +kernel

private def scope (start stop : Nat) : ModuleExamples.Outcome :=
  .violation .private_name "hash" ⟨start, stop⟩ 360

example : outcome "class C{m(){return this.#π}}" = scope 24 27 := by decide +kernel
example : outcome "class C{m(o){return #x in o}}" .mjs = scope 20 22 := by decide +kernel
example : outcome "class C{#x;m(){return this?.#y}}" .jsx = scope 28 30 := by decide +kernel
example : outcome "class C extends o.#x {#x}" = scope 18 20 := by decide +kernel
example : outcome "class C{#x;m(){return super.#x}}" = scope 28 30 := by decide +kernel
example : outcome "class C{#x;m(o){for(#x in o);}}" = scope 20 22 := by decide +kernel
example : outcome "class C{m(){return this.#x}}break;" = scope 24 26 := by decide +kernel
example : accepted "class C{#x;m(o){return class extends o.#x {}}}" .cjs =
    true := by decide +kernel

end Spec.TypeScript.JavaScript.PrivateExamples
