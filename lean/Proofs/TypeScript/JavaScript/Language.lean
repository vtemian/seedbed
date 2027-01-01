import Proofs.TypeScript.View
import Spec.TypeScript.JavaScript.Grammar

namespace seedbed_typescript.parser

open Spec.TypeScript

def full.javascript.SourceType.spec : full.javascript.SourceType → JavaScript.SourceType
  | .Script => .script
  | .Module => .module

def reader.specLanguage : Option full.javascript.SourceType → JavaScript.Language
  | none => .typescript
  | some goal => .javascript goal.spec

end seedbed_typescript.parser
