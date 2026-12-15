import Proofs.Parser.PrimaryCallDef
import Proofs.Parser.CmpPairs
import Proofs.Parser.ListSpec
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

structure StubsAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) : Prop where

theorem stubsAgree_noMatch (toks : alloc.vec.Vec token.Token) (src : Slice U8) :
    StubsAgree Spec.noMatchStubs toks src where

end seedbed_python.parser
