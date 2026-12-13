import Proofs.Parser.Top
import Proofs.Parser.PrimaryCalls
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev ListFn := Slice U8 → Parser → Usize → Usize →
  Result (core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError × Parser)

def HitOkLW (k : Nat) (toks : alloc.vec.Vec token.Token) (pos : Usize) (s : Parser) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    (hit.value.val.length + pos.val ≤ hit.«end».val + k ∨ hit.value.val.length = 1) ∧
    ∀ id ∈ hit.value.val, id.val < s.arena.nodes.val.length
  | .Ok none => True
  | .Err _ => True

abbrev HitOkL := HitOkLW 0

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

def AgreesL (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p fuel : Nat) (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => SpecAns st src toks rule p .noMatch
  | .Ok (some hit) => ∃ vs, SpecAns st src toks rule p (.matched (.nodes vs) hit.«end».val) ∧
    MeansAll nodes hit.value.val vs
  | .Err (.InvalidSyntax _) => SpecAns st src toks rule p .error
  | .Err (.TooDeep _) => Spec.parseRule (Spec.grammar st) src toks fuel rule p = none
  | .Err .TooLarge => nodes.Big

def ListPostW (k : Nat) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (rule : Spec.Rule) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOkLW k toks pos s' r ∧ SolidL toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    AgreesL st (specSrc src) (specToks toks) rule pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

abbrev ListPost := @ListPostW 0

def ListSpecW (k : Nat) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (rule : Spec.Rule)
    (f : ListFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => ListPostW k st toks src seeds rule pos (b.val / 2) s r s' ⦄

abbrev ListSpec := @ListSpecW 0

def FileEnd (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok (some hit) => 0 < hit.«end».val ∧ ∃ h : hit.«end».val - 1 < toks.val.length,
    (toks.val[hit.«end».val - 1]).kind = .EndOfFile
  | .Ok none => True
  | .Err _ => True

def FilePost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ FileEnd toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    Agrees st (specSrc src) (specToks toks) .file pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def FileSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (f : RuleFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .file seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => FilePost st toks src seeds pos (b.val / 2) s r s' ⦄

def StmtPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (rule : Spec.Rule) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ StmtEnd toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    Agrees st (specSrc src) (specToks toks) rule pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def StmtSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (rule : Spec.Rule)
    (f : RuleFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => StmtPost st toks src seeds rule pos (b.val / 2) s r s' ⦄

end seedbed_python.parser
