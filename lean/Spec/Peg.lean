import SeedbedPython.Types

namespace Spec

open seedbed_python

deriving instance DecidableEq for token.TokenKind

abbrev TokenKind := token.TokenKind

structure Tok where
  kind : TokenKind
  start : Nat
  stop : Nat

inductive Peg (R : Type) where
  | tok (kind : TokenKind)
  | soft (word : List Nat)
  | ref (rule : R)
  | seq (items : List (Peg R))
  | choice (alts : List (Peg R))
  | opt (e : Peg R)
  | star (e : Peg R)
  | plus (e : Peg R)
  | gather (sep e : Peg R)
  | ahead (e : Peg R)
  | notAhead (e : Peg R)
  | cut
  | forced (kind : TokenKind)

def Peg.never {R : Type} : Peg R := .choice []

namespace Body

def word (s : String) : List Nat := s.toList.map Char.toNat

def rule {R : Type} (alts : List (List (Peg R))) : Peg R := .choice (alts.map .seq)

end Body

mutual

def Peg.mayStayW {R : Type} (adv : R → Bool) (e : Peg R) : Bool :=
  match e with
  | .tok _ => false
  | .soft _ => false
  | .forced _ => false
  | .cut => true
  | .ref r => !adv r
  | .seq items => Peg.allStayW adv items
  | .choice alts => Peg.anyStayW adv alts
  | .opt _ => true
  | .star _ => true
  | .plus e => e.mayStayW adv
  | .gather _ e => e.mayStayW adv
  | .ahead _ => true
  | .notAhead _ => true
termination_by structural e

def Peg.allStayW {R : Type} (adv : R → Bool) (items : List (Peg R)) : Bool :=
  match items with
  | [] => true
  | e :: rest => e.mayStayW adv && Peg.allStayW adv rest
termination_by structural items

def Peg.anyStayW {R : Type} (adv : R → Bool) (alts : List (Peg R)) : Bool :=
  match alts with
  | [] => false
  | e :: rest => e.mayStayW adv || Peg.anyStayW adv rest
termination_by structural alts

end

def Peg.isCut {R : Type} : Peg R → Bool
  | .cut => true
  | _ => false

inductive PTree (V : Type) where
  | tok (index : Nat)
  | val (v : V)
  | seq (items : List (PTree V))
  | alt (index : Nat) (t : PTree V)
  | opt (t : Option (PTree V))
  | list (items : List (PTree V))
  | empty

inductive Res (V : Type) where
  | ok (t : PTree V) (stop : Nat)
  | fail
  | cutFail
  | error

inductive Outcome (V : Type) where
  | matched (v : V) (stop : Nat)
  | noMatch
  | error
  deriving DecidableEq

def Res.outcome {V : Type} : Res V → Outcome V
  | .ok (.val v) q => .matched v q
  | .ok _ _ => .noMatch
  | .fail => .noMatch
  | .cutFail => .noMatch
  | .error => .error

structure Grammar (R V : Type) where
  body : R → Peg R
  leftRec : R → Bool
  leader : R → Option R
  action : List Nat → List Tok → R → Nat → Nat → PTree V → V

abbrev Seeds (R V : Type) := List (R × Nat × Res V)

def kindAt (toks : List Tok) (p : Nat) : Option TokenKind :=
  (toks[p]?).map Tok.kind

def textOf (src : List Nat) (t : Tok) : List Nat :=
  (src.drop t.start).take (t.stop - t.start)

def softAt (src : List Nat) (toks : List Tok) (p : Nat) (word : List Nat) : Bool :=
  match toks[p]? with
  | some t =>
    decide (t.kind = .Name) && decide (t.start ≤ t.stop) && decide (t.stop ≤ src.length) &&
      decide (textOf src t = word)
  | none => false

def seedFor {R V : Type} [DecidableEq R] : Seeds R V → R → Nat → Option (Res V)
  | [], _, _ => none
  | (r0, p0, s) :: rest, r, p => if r0 = r ∧ p0 = p then some s else seedFor rest r p

def Grammar.keep {R V : Type} [DecidableEq R] (g : Grammar R V) (r : R) (seeds : Seeds R V) :
    Seeds R V :=
  match g.leader r with
  | none => []
  | some l => seeds.filter fun s => decide (s.1 = l)

def optRes {V : Type} (p : Nat) : Res V → Res V
  | .ok t q => .ok (.opt (some t)) q
  | .error => .error
  | .fail => .ok (.opt none) p
  | .cutFail => .ok (.opt none) p

def aheadRes {V : Type} (p : Nat) : Res V → Res V
  | .ok _ _ => .ok .empty p
  | .error => .error
  | .fail => .fail
  | .cutFail => .fail

def notAheadRes {V : Type} (p : Nat) : Res V → Res V
  | .ok _ _ => .fail
  | .error => .error
  | .fail => .ok .empty p
  | .cutFail => .ok .empty p

def plusRes {V : Type} : Res V → Res V
  | .ok (.list []) _ => .fail
  | r => r

def ruleRes {R V : Type} (g : Grammar R V) (src : List Nat) (toks : List Tok) (r : R) (p : Nat) : Res V → Res V
  | .ok t q => .ok (.val (g.action src toks r p q t)) q
  | .error => .error
  | .fail => .fail
  | .cutFail => .fail

def afterSep {V : Type} (sep : Option (Res V)) (k : Nat → Option (Res V)) : Option (Res V) :=
  sep.bind fun
    | .ok _ q => k q
    | .error => some .error
    | .fail => some .fail
    | .cutFail => some .fail

def iterate {V : Type} (step : Nat → Option (Res V)) : Nat → Nat → List (PTree V) → Option (Res V)
  | 0, _, _ => none
  | k + 1, p, acc => (step p).bind fun
    | .ok t q => if p < q then iterate step k q (acc ++ [t]) else some (.ok (.list acc) p)
    | .error => some .error
    | .fail => some (.ok (.list acc) p)
    | .cutFail => some (.ok (.list acc) p)

def growLoop {V : Type} (round : Res V → Option (Res V)) : Nat → Res V → Nat → Option (Res V)
  | 0, _, _ => none
  | k + 1, best, bestEnd => (round best).bind fun
    | .ok t q => if bestEnd < q then growLoop round k (.ok t q) q else some best
    | .error => some .error
    | .fail => some best
    | .cutFail => some best

section

variable {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Tok)
  (call : Nat → R → Option (Res V)) (seeds : Seeds R V)

mutual

def exec (e : Peg R) (p : Nat) : Option (Res V) :=
  match e with
  | .tok k => some (if kindAt toks p = some k then .ok (.tok p) (p + 1) else .fail)
  | .soft w => some (if softAt src toks p w then .ok (.tok p) (p + 1) else .fail)
  | .forced k => some (if kindAt toks p = some k then .ok (.tok p) (p + 1) else .error)
  | .cut => some (.ok .empty p)
  | .ref r =>
    match seedFor seeds r p with
    | some s => some s
    | none => call p r
  | .seq items => execSeq items false [] p
  | .choice alts => execChoice alts 0 p
  | .opt e => (exec e p).map (optRes p)
  | .star e => iterate (fun q => exec e q) (toks.length + 1) p []
  | .plus e => (iterate (fun q => exec e q) (toks.length + 1) p []).map plusRes
  | .gather sep e => (exec e p).bind fun
    | .ok t q => iterate (fun q => afterSep (exec sep q) (fun q' => exec e q')) (toks.length + 1) q [t]
    | .error => some .error
    | .fail => some .fail
    | .cutFail => some .fail
  | .ahead e => (exec e p).map (aheadRes p)
  | .notAhead e => (exec e p).map (notAheadRes p)
termination_by structural e

def execSeq (items : List (Peg R)) (cut : Bool) (acc : List (PTree V)) (p : Nat) :
    Option (Res V) :=
  match items with
  | [] => some (.ok (.seq acc) p)
  | e :: rest => (exec e p).bind fun
    | .ok t q => execSeq rest (cut || e.isCut) (acc ++ [t]) q
    | .fail => some (if cut then .cutFail else .fail)
    | .cutFail => some (if cut then .cutFail else .fail)
    | .error => some .error
termination_by structural items

def execChoice (alts : List (Peg R)) (i : Nat) (p : Nat) : Option (Res V) :=
  match alts with
  | [] => some .fail
  | a :: rest => (exec a p).bind fun
    | .ok t q => some (.ok (.alt i t) q)
    | .fail => execChoice rest (i + 1) p
    | .cutFail => some .fail
    | .error => some .error
termination_by structural alts

end

end

def run {R V : Type} [DecidableEq R] (g : Grammar R V) (src : List Nat) (toks : List Tok) :
    Nat → Seeds R V → Nat → R → Option (Res V)
  | 0, _, _, _ => none
  | n + 1, seeds, p, r =>
    let go := fun kept =>
      if g.leftRec r then
        growLoop (fun best => (exec src toks (run g src toks n ((r, p, best) :: kept))
          ((r, p, best) :: kept) (g.body r) p).map (ruleRes g src toks r p)) (toks.length + 1) .fail p
      else (exec src toks (run g src toks n kept) kept (g.body r) p).map (ruleRes g src toks r p)
    match g.leader r with
    | none => go []
    | some l => go (seeds.filter fun s => decide (s.1 = l))

def parseRule {R V : Type} [DecidableEq R] (g : Grammar R V) (src : List Nat) (toks : List Tok)
    (fuel : Nat) (r : R) (p : Nat) : Option (Outcome V) :=
  (run g src toks fuel [] p r).map Res.outcome

end Spec
