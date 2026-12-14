import Proofs.Parser.TryStmtTailFinish
import Proofs.Parser.LambdaStarSeq
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agree_embed {G H : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : ∀ x, Eventually G x → Eventually H x) (hnone : ∀ f, G f = none → H f = none)
    (h : Agree G f Q L r) : Agree H f Q L r := by
  match r, h with
  | .Ok none, h => exact hev _ h
  | .Ok (some hit), ⟨t, e, hq⟩ => exact ⟨t, hev _ e, hq⟩
  | .Err (.InvalidSyntax _), h => exact hev _ h
  | .Err (.TooDeep _), h => exact hnone f h
  | .Err .TooLarge, h => exact h

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem try_head_ev (rest : List (Spec.Peg Spec.Rule)) (p e0 : Nat) (bs : List Spec.Node)
    {x : Spec.Res Spec.Value}
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) (.matched (.nodes bs) e0))
    (h : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest
      [.tok p, .tok (p + 1), .val (.nodes bs)] e0) x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (tryHeadItems rest) [] p) x :=
  ev_tok_yes st _ _ _ _ _ p hk0 (ev_forced_yes st _ _ _ _ _ (p + 1) hk1
    (ev_ref_ok st _ _ .block _ _ _ _ _ (ev_run hsb) (by simpa using h)))

theorem try_head_none (rest : List (Spec.Peg Spec.Rule)) (p e0 f : Nat) (bs : List Spec.Node)
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) (.matched (.nodes bs) e0))
    (h : SQ st (specSrc src) (specToks toks) f rest [.tok p, .tok (p + 1), .val (.nodes bs)] e0 = none) :
    SQ st (specSrc src) (specToks toks) f (tryHeadItems rest) [] p = none :=
  sq_tok_none st _ _ _ _ _ p f hk0 (sq_forced_none st _ _ _ _ _ (p + 1) f hk1
    (sq_ref_ok_none st _ _ .block _ _ _ _ _ f (ev_run hsb) (by simpa using h)))

theorem try_head_tok_miss (rest : List (Spec.Peg Spec.Rule)) (p : Nat)
    (hk0 : Spec.kindAt (specToks toks) p ≠ some .KwTry) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (tryHeadItems rest) [] p) .fail :=
  ev_tok_no st _ _ _ _ _ _ hk0

theorem try_head_forced_miss (rest : List (Spec.Peg Spec.Rule)) (p : Nat)
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) ≠ some .Colon) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (tryHeadItems rest) [] p) .error :=
  ev_tok_yes st _ _ _ _ _ p hk0 (forced_miss st _ _ _ _ _ _ hk1)

theorem try_head_block_fail (rest : List (Spec.Peg Spec.Rule)) (p : Nat)
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) .noMatch) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (tryHeadItems rest) [] p) .fail :=
  ev_tok_yes st _ _ _ _ _ p hk0 (ev_forced_yes st _ _ _ _ _ (p + 1) hk1
    (ev_ref_fail st _ _ .block _ _ _ (ev_run hsb)))

theorem try_head_block_error (rest : List (Spec.Peg Spec.Rule)) (p : Nat)
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (tryHeadItems rest) [] p) .error :=
  ev_tok_yes st _ _ _ _ _ p hk0 (ev_forced_yes st _ _ _ _ _ (p + 1) hk1
    (ev_ref_error st _ _ .block _ _ _ (ev_run hsb)))

theorem try_head_block_deep (rest : List (Spec.Peg Spec.Rule)) (p f : Nat)
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hn : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] (p + 1 + 1) .block = none) :
    SQ st (specSrc src) (specToks toks) f (tryHeadItems rest) [] p = none :=
  sq_tok_none st _ _ _ _ _ p f hk0 (sq_forced_none st _ _ _ _ _ (p + 1) f hk1
    (ev_ref_none st _ _ .block _ _ _ _ hn))

theorem try_alt0_ev (p e0 q : Nat) (bs fs : List Spec.Node)
    {x : Spec.Res Spec.Value}
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) (.matched (.nodes bs) e0))
    (hsf : SpecAns st (specSrc src) (specToks toks) .finally_block e0 (.matched (.nodes fs) q))
    (h : x = .ok (.seq [.tok p, .tok (p + 1), .val (.nodes bs), .val (.nodes fs)]) q) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (tryHeadItems [.ref .finally_block]) [] p) x := by
  subst h
  exact try_head_ev st src toks _ p e0 bs hk0 hk1 hsb
    (ev_ref_ok st _ _ .finally_block _ _ _ _ _ (ev_run hsf) (eventually_const (fun n => rfl)))

theorem try_altN_ok (star : Bool) (p e0 q : Nat) (bs : List Spec.Node) (b : Spec.PTree Spec.Value)
    (L : List (Spec.PTree Spec.Value)) {T : Spec.Res Spec.Value}
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) (.matched (.nodes bs) e0))
    (hI : IterAns (StepN st src toks (tryRule star)) toks.val.length [] e0 (.ok (.list (b :: L)) q))
    (hT : Eventually (fun n => SQ st (specSrc src) (specToks toks) n tryTailItems
      [.tok p, .tok (p + 1), .val (.nodes bs), .list (b :: L)] q) T) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) p n (tryAltN (tryRule star))) T :=
  try_head_ev st src toks _ p e0 bs hk0 hk1 hsb
    (ev_plus_ok st src toks _ _ _ _ _ _ _ _ hI (by simpa using hT))

theorem try_altN_none_after (star : Bool) (p e0 q f : Nat) (bs : List Spec.Node) (b : Spec.PTree Spec.Value)
    (L : List (Spec.PTree Spec.Value))
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) (.matched (.nodes bs) e0))
    (hI : IterAns (StepN st src toks (tryRule star)) toks.val.length [] e0 (.ok (.list (b :: L)) q))
    (hT : SQ st (specSrc src) (specToks toks) f tryTailItems
      [.tok p, .tok (p + 1), .val (.nodes bs), .list (b :: L)] q = none) :
    cx st (specSrc src) (specToks toks) p f (tryAltN (tryRule star)) = none :=
  try_head_none st src toks _ p e0 f bs hk0 hk1 hsb
    (none_plus_after st src toks _ _ _ _ _ _ _ _ hI (by simpa using hT))

theorem try_altN_empty (star : Bool) (p e0 : Nat) (bs : List Spec.Node)
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) (.matched (.nodes bs) e0))
    (hI : IterAns (StepN st src toks (tryRule star)) toks.val.length [] e0 (.ok (.list []) e0)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) p n (tryAltN (tryRule star))) .fail :=
  try_head_ev st src toks _ p e0 bs hk0 hk1 hsb (ev_plus_empty st src toks _ _ _ _ _ hI)

theorem try_altN_err (star : Bool) (p e0 : Nat) (bs : List Spec.Node)
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) (.matched (.nodes bs) e0))
    (hI : IterAns (StepN st src toks (tryRule star)) toks.val.length [] e0 .error) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) p n (tryAltN (tryRule star))) .error :=
  try_head_ev st src toks _ p e0 bs hk0 hk1 hsb (ev_plus_err st src toks _ _ _ _ hI)

theorem try_altN_deep (star : Bool) (p e0 f : Nat) (bs : List Spec.Node)
    (hk0 : Spec.kindAt (specToks toks) p = some .KwTry)
    (hk1 : Spec.kindAt (specToks toks) (p + 1) = some .Colon)
    (hsb : SpecAns st (specSrc src) (specToks toks) .block (p + 1 + 1) (.matched (.nodes bs) e0))
    (hI : IterNone (StepN st src toks (tryRule star)) f [] e0) :
    cx st (specSrc src) (specToks toks) p f (tryAltN (tryRule star)) = none :=
  try_head_none st src toks _ p e0 f bs hk0 hk1 hsb (none_plus_here st src toks _ _ _ _ _ hI)

end

end seedbed_python.parser
