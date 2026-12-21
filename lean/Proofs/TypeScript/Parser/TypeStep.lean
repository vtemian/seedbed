import Proofs.TypeScript.Parser.Delimited
import Spec.TypeScript.Grammar
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

def TypeSpec (src : Slice U8) (depth : Usize) : Prop :=
  ∀ (s : Parser) (pos : Usize), s.log.Valid →
    parse_type src s pos depth ⦃ r out => NodePost (specSource src) s r out
      (run grammar (specSource src) depth.val .type (.root (specMode s.mode)) pos.val) ⦄

def ArgumentsSpec (src : Slice U8) (depth : Usize) : Prop :=
  ∀ (s : Parser) (pos : Usize), s.log.Valid →
    parse_type_arguments src s pos depth ⦃ r out => DelimitedPost (specSource src) true s r out
      (run grammar (specSource src) depth.val .type_arguments (.root (specMode s.mode)) pos.val) ⦄

end seedbed_typescript.parser.types
