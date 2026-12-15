import Proofs.Parser.DelTargetsSolid
import Proofs.Parser.StubsNoMatch
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def OpenSeqSolid (toks : alloc.vec.Vec token.Token) (src : Slice U8) (st : Spec.Stubs) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .open_sequence_pattern seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    pattern.parse_open_sequence_pattern src s pos b ⦃ r _ => SolidEndL toks r ⦄

def OpenSeqAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) : Prop :=
  ListSpec st toks src .open_sequence_pattern pattern.parse_open_sequence_pattern b ∧
    OpenSeqSolid toks src st b

theorem open_sequence_pattern_stub_solid (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) : OpenSeqSolid toks src st b := by
  intro seeds s pos _ _ _ _ _ _ _
  unfold pattern.parse_open_sequence_pattern
  step as ⟨r, hr⟩
  subst hr
  simp only [SolidEndL]

theorem open_sequence_pattern_stub_agree (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) : OpenSeqAgree Spec.noMatchStubs toks src b :=
  ⟨stub_list_spec toks src .open_sequence_pattern rfl pattern.parse_open_sequence_pattern
    (fun _ _ _ _ => by simp [pattern.parse_open_sequence_pattern, not_yet, no_match]) b,
    open_sequence_pattern_stub_solid _ toks src b⟩

end seedbed_python.parser
