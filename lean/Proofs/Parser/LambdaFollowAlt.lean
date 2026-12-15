import Proofs.Parser.Ahead
import Proofs.Parser.Lookahead
import Proofs.Parser.ParamFollow
import Proofs.Parser.LambdaBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def followKind : lambda.Follow → token.TokenKind
  | .Comma => .Comma
  | .Colon => .Colon

def followPeg : lambda.Follow → Spec.Peg Spec.Rule
  | .Comma => .tok .Comma
  | .Colon => .ahead (.tok .Colon)

def followTail : lambda.Follow → Nat → Spec.PTree Spec.Value
  | .Comma, e => .tok e
  | .Colon, _ => .empty

def followEnd : lambda.Follow → Nat → Nat
  | .Comma, e => e + 1
  | .Colon, e => e

def followK (toks : List Spec.Tok) (follow : lambda.Follow) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => if Spec.kindAt toks q = some (followKind follow)
      then some (.ok (.seq [t, followTail follow q]) (followEnd follow q)) else some .fail
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

theorem follow_eq (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) (N : Spec.Rule)
    (follow : lambda.Follow) :
    cx st src toks p n (.seq [.ref N, followPeg follow]) =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (followK toks follow) := by
  simp only [cx, Spec.exec, Spec.execSeq, Spec.seedFor]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  funext res
  cases res with
  | ok t q =>
    cases follow
    · by_cases hk : Spec.kindAt toks q = some .Comma <;>
        simp_all [followK, followPeg, followKind, followTail, followEnd, Spec.Peg.isCut, Spec.exec]
    · by_cases hk : Spec.kindAt toks q = some .Colon <;>
        simp_all [followK, followPeg, followKind, followTail, followEnd, Spec.Peg.isCut, Spec.exec, Spec.aheadRes]
  | fail => simp [followK]
  | cutFail => simp [followK]
  | error => simp [followK]

theorem follows_exact (s : Parser) (pos : Usize) (follow : lambda.Follow) :
    lambda.follows s pos follow ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = followKind follow ⦄ := by
  unfold lambda.follows
  cases follow
  · exact at_kind_spec s pos .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
  · exact at_kind_spec s pos .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])

theorem follow_width_exact (follow : lambda.Follow) :
    lambda.Follow.width follow ⦃ w => w.val = followEnd follow 0 ⦄ := by
  cases follow <;> simp [lambda.Follow.width, followEnd]

def followWidth : lambda.Follow → Nat
  | .Comma => 1
  | .Colon => 0

def lambdaKit : FollowKit where
  F := lambda.Follow
  follows := lambda.follows
  width := lambda.Follow.width
  kind := followKind
  pegs := fun f => [followPeg f]
  tails := fun f e => [followTail f e]
  w := followWidth
  w_le := fun f => by cases f <;> simp [followWidth]
  w_layout := fun f h => by cases f <;> simp_all [followWidth, followKind, Spec.isLayoutKind]
  follows_exact := follows_exact
  width_exact := fun f => by cases f <;> simp [lambda.Follow.width, followWidth]
  pegs_exec := fun st src toks n acc p f => by
    cases f
    · by_cases h : Spec.kindAt toks p = some .Comma <;>
        simp [SQ, Spec.execSeq, Spec.exec, followPeg, followKind, followTail, followWidth, h]
    · by_cases h : Spec.kindAt toks p = some .Colon <;>
        simp [SQ, Spec.execSeq, Spec.exec, followPeg, followKind, followTail, followWidth, h,
          Spec.aheadRes]

def thenFn (fN : RuleFn) (follow : lambda.Follow) : RuleFn := thenK lambdaKit fN follow

theorem param_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : lambda.Follow) :
    lambda.param_then src s pos b follow = thenFn lambda.parse_lambda_param follow src s pos b := by
  unfold lambda.param_then thenFn thenK
  rfl

theorem then_follow_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (follow : lambda.Follow) (pos y : Usize)
    (hact : ∀ q e v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.val (.node v), followTail follow e])) = .node v)
    (f : Nat) (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (thenFn fN follow) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ref N, followPeg follow])) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) :=
  then_follow_alt_k lambdaKit st toks src seeds R N i fN follow pos y hact f hfit he hp hf hT

end seedbed_python.parser
