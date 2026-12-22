import Proofs.TypeScript.Parser.FullMeaning
import Spec.TypeScript.Full.Body
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser.full

open Spec.TypeScript

def Extends (s out : Parser) : Prop :=
  out.mode = s.mode ∧ out.log.Valid ∧ s.nodes.val <+: out.nodes.val ∧
  s.log.tokens <+: out.log.tokens

theorem Extends.refl {s : Parser} (h : s.log.Valid) : Extends s s :=
  ⟨rfl, h, by simp, by simp⟩

theorem Extends.trans {s t out : Parser} (h : Extends s t) (h' : Extends t out) : Extends s out :=
  ⟨h'.1.trans h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

def FailurePost {B : Type} (s out : Parser) (e : error.ParseError)
    (answer : Initial.Reply B) : Prop :=
  match e with
  | .Miss => out.log.tokens = s.log.tokens ∧ answer = .fail .miss
  | .Lexical err => answer = .fail (.lexical (specLexError err))
  | .SyntaxError offset => answer = .fail (.syntaxError offset.val)
  | .Exhausted => answer = .fail .exhausted
  | .TooLarge => U32.max < out.nodes.val.length ∨ Usize.max ≤ out.log.slots.val.length

def HitPost {B : Type} (s out : Parser) (rel : B → Nat → Prop)
    (answer : Initial.Reply B) : Prop :=
  ∃ v stop tr, answer = .hit v stop tr ∧ rel v stop ∧
    out.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens

def Post {A B : Type} (rel : Parser → A → B → Nat → Prop) (s : Parser)
    (r : core.result.Result A error.ParseError) (out : Parser) (answer : Initial.Reply B) : Prop :=
  Extends s out ∧
  match r with
  | .Err e => FailurePost s out e answer
  | .Ok p => HitPost s out (rel out p) answer

def NodeRel (src : Source) (out : Parser) (p : Parsed) (v : Full.Node) (stop : Nat) : Prop :=
  stop = p.span.stop.val ∧ v.span = specSpan p.span ∧ Means src out p.id v

abbrev NodePost (src : Source) := Post (NodeRel src)

theorem NodeRel.grow {src : Source} {s out : Parser} {p : Parsed} {v : Full.Node} {stop : Nat}
    (h : NodeRel src s p v stop) (hp : Extends s out) : NodeRel src out p v stop :=
  ⟨h.1, h.2.1, h.2.2.grow hp.2.2.1⟩

end seedbed_typescript.parser.full
