import Proofs.Parser.Top
import Proofs.Parser.PrimaryCalls
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev ListFn := Slice U8 → Parser → Usize → Usize →
  Result (core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError × Parser)

def HitOkL (toks : alloc.vec.Vec token.Token) (pos : Usize) (s : Parser) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    (hit.value.val.length + pos.val ≤ hit.«end».val ∨ hit.value.val.length = 1) ∧
    ∀ id ∈ hit.value.val, id.val < s.arena.nodes.val.length
  | .Ok none => True
  | .Err _ => True

def NotEof (toks : alloc.vec.Vec token.Token) (e : Nat) : Prop :=
  0 < e ∧ ∃ h : e - 1 < toks.val.length, (toks.val[e - 1]).kind ≠ .EndOfFile

def SolidL (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok (some hit) => NotEof toks hit.«end».val
  | .Ok none => True
  | .Err _ => True

def StmtEnd (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok (some hit) => NotEof toks hit.«end».val
  | .Ok none => True
  | .Err _ => True

def AgreesL (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p fuel : Nat) (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => SpecAns src toks rule p .noMatch
  | .Ok (some hit) => ∃ vs, SpecAns src toks rule p (.matched (.nodes vs) hit.«end».val) ∧
    MeansAll nodes hit.value.val vs
  | .Err (.InvalidSyntax _) => SpecAns src toks rule p .error
  | .Err (.TooDeep _) => Spec.parseRule Spec.pythonGrammar src toks fuel rule p = none
  | .Err .TooLarge => nodes.Big

def ListPost (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (rule : Spec.Rule) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOkL toks pos s' r ∧ SolidL toks r ∧
    IfOk r (MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    AgreesL (specSrc src) (specToks toks) rule pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def ListSpec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (rule : Spec.Rule)
    (f : ListFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => ListPost toks src seeds rule pos (b.val / 2) s r s' ⦄

def FileEnd (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok (some hit) => 0 < hit.«end».val ∧ ∃ h : hit.«end».val - 1 < toks.val.length,
    (toks.val[hit.«end».val - 1]).kind = .EndOfFile
  | .Ok none => True
  | .Err _ => True

def FilePost (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ FileEnd toks r ∧
    IfOk r (MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    Agrees (specSrc src) (specToks toks) .file pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def FileSpec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (f : RuleFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .file seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => FilePost toks src seeds pos (b.val / 2) s r s' ⦄

def StmtPost (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (rule : Spec.Rule) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ StmtEnd toks r ∧
    IfOk r (MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    Agrees (specSrc src) (specToks toks) rule pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def StmtSpec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (rule : Spec.Rule)
    (f : RuleFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => StmtPost toks src seeds rule pos (b.val / 2) s r s' ⦄

end seedbed_python.parser
