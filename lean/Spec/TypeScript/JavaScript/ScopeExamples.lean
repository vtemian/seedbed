import Spec.TypeScript.JavaScript.File
import Spec.TypeScript.JavaScript.PrivateScope

namespace Spec.TypeScript.JavaScript.PrivateScope

private def ranges (text : String) (kind : FileKind := .js) : Option (List Span) :=
  let src := Spec.Lexical.utf8_text text
  match parse src kind .script 128 with
  | .hit f _ _ => some (issues src (tree src f))
  | .fail _ => none

example : ranges "class C{m(){return this.#π}}" = some [⟨24, 27⟩] := by decide +kernel
example : ranges "class C{m(o){return #x in o}}" .mjs = some [⟨20, 22⟩] := by decide +kernel
example : ranges "class C{#x;m(){return this?.#y}}" = some [⟨28, 30⟩] := by decide +kernel
example : ranges "class C extends o.#x {#x}" = some [⟨18, 20⟩] := by decide +kernel
example : ranges "class C{m(){class D{#x}return this.#x}}" =
    some [⟨35, 37⟩] := by decide +kernel
example : ranges "class C{#x;m(){return super.#x}}" = some [⟨28, 30⟩] := by decide +kernel
example : ranges "class C{#x;m(o){for(#x in o);}}" = some [⟨20, 22⟩] := by decide +kernel
example : ranges "class C{#x;m(){return #x;}}" = some [⟨22, 24⟩] := by decide +kernel
example : ranges "o.#x;class C{#x}o?.#x" = some [⟨2, 4⟩, ⟨19, 21⟩] := by decide +kernel
example : ranges "<A>{o?.#x}</A>" .jsx = some [⟨7, 9⟩] := by decide +kernel
example : ranges "class C{#Aa;m(){this.#Aa;this.#BB}}" =
    some [⟨30, 33⟩] := by decide +kernel
example : ranges "class C{#x;m(){this.#x}}class D{m(){this.#x}}" =
    some [⟨41, 43⟩] := by decide +kernel

example : ranges "class C{m(o){return o?.#x} #\\u0078}" .cjs = some [] := by decide +kernel
example : ranges "class C{static{this.#x}static #x}" = some [] := by decide +kernel
example : ranges "class C{[o.#x](){} #x}" = some [] := by decide +kernel
example : ranges "class C{m(){return this.#\\u0078} #x(){}}" = some [] := by decide +kernel
example : ranges "class C{get #x(){}m(){return super.x.#x}}" = some [] := by decide +kernel
example : ranges "class C{set #x(v){}m(o){return #x in o}}" = some [] := by decide +kernel
example : ranges "class C{#x;m(o){return function(){return o.#x}}}" = some [] := by decide +kernel
example : ranges "class C{#x;m(o){return class {m(){return #x in o}}}}" =
    some [] := by decide +kernel
example : ranges "class C{#x;m(o){return class extends o.#x {}}}" =
    some [] := by decide +kernel
example : ranges "class C{#x;m(o){return <A>{o?.#x}</A>}}" .jsx = some [] := by decide +kernel
example : ranges "class C{#Aa;#BB;m(){this.#BB;this.#\\u0041a}}" =
    some [] := by decide +kernel
example : ranges "class C{#x;m(){this.#x;class D{#y;m(){this.#y;this.#x}}this.#x}}" =
    some [] := by decide +kernel

end Spec.TypeScript.JavaScript.PrivateScope
