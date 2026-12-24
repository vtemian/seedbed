import Proofs.TypeScript.View
import Spec.TypeScript.Lexical.StringUnit
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.string_escape

def specKind : StringUnitKind → Spec.TypeScript.StringUnitKind
  | .Raw => .raw
  | .Simple => .simple
  | .Identity => .identity
  | .Hex => .hex
  | .Fixed => .fixed
  | .Braced => .braced
  | .Continuation => .continuation

def specUnit (u : StringUnit) : Spec.TypeScript.StringUnit :=
  ⟨u.value.map (·.val), u.next.val, specKind u.kind⟩

end seedbed_typescript.scanner.string_escape
