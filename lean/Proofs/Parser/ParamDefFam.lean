import Proofs.Parser.ParamFam
import Proofs.Parser.LambdaFollowAlt
import Proofs.Parser.ParameterTotal
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def defFollowKind : parameter.Follow → token.TokenKind
  | .Comma => .Comma
  | .Rpar => .Rpar

def defFollowWidth : parameter.Follow → Nat
  | .Comma => 1
  | .Rpar => 0

def defKit : FollowKit where
  F := parameter.Follow
  follows := parameter.follows
  width := parameter.Follow.width
  kind := defFollowKind
  pegs := fun f => match f with
    | .Comma => [.tok .Comma, .opt Spec.Peg.never]
    | .Rpar => [.opt Spec.Peg.never, .ahead (.tok .Rpar)]
  tails := fun f e => match f with
    | .Comma => [.tok e, .opt none]
    | .Rpar => [.opt none, .empty]
  w := defFollowWidth
  w_le := fun f => by cases f <;> simp [defFollowWidth]
  w_layout := fun f h => by cases f <;> simp_all [defFollowWidth, defFollowKind, Spec.isLayoutKind]
  follows_exact := fun s pos f => by
    unfold parameter.follows
    cases f
    · exact at_kind_spec s pos .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    · exact at_kind_spec s pos .Rpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
  width_exact := fun f => by cases f <;> simp [parameter.Follow.width, defFollowWidth]
  pegs_exec := fun st src toks n acc p f => by
    cases f
    · by_cases h : Spec.kindAt toks p = some .Comma <;>
        simp [SQ, Spec.execSeq, Spec.exec, defFollowKind, defFollowWidth, h, Spec.Peg.never, Spec.execChoice, Spec.optRes,
          Spec.Peg.isCut]
    · by_cases h : Spec.kindAt toks p = some .Rpar <;>
        simp [SQ, Spec.execSeq, Spec.exec, defFollowKind, defFollowWidth, h, Spec.Peg.never, Spec.execChoice, Spec.optRes,
          Spec.aheadRes, Spec.Peg.isCut]

end seedbed_python.parser
