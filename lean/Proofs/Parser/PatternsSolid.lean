import Proofs.Parser.DelTargetsSolid
import Proofs.Parser.PrimaryCallDef
import Proofs.Parser.CmpPairs
import Proofs.Parser.ListSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def OpenSeqSolid (toks : alloc.vec.Vec token.Token) (src : Slice U8) (st : Spec.Stubs) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .open_sequence_pattern seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    pattern.parse_open_sequence_pattern src s pos b ⦃ r _ => SolidEndL toks r ⦄

end seedbed_python.parser
