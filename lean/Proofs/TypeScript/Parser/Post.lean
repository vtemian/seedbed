import Proofs.TypeScript.Parser.State
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

abbrev Outcome (A : Type) := core.result.Result A error.ParseError

abbrev Computation (A : Type) := Result (Outcome A × Parser)

def Post {A B : Type} (closed : Bool) (last : A → Nat) (rel : Parser → A → B → Prop)
    (s : Parser) (r : Outcome A) (out : Parser) (answer : Reply B) : Prop :=
  out.mode = s.mode ∧ out.log.Valid ∧ s.arena.nodes.val <+: out.arena.nodes.val ∧
  s.log.tokens <+: out.log.tokens ∧
  match r with
  | .Err .Miss => (closed = true → out.log.tokens = s.log.tokens) ∧ answer = .fail .miss
  | .Err (.Lexical e) => answer = .fail (.lexical (specLexError e))
  | .Err (.SyntaxError offset) => answer = .fail (.syntaxError offset.val)
  | .Err .Exhausted => answer = .fail .exhausted
  | .Err .TooLarge => U32.max < out.arena.nodes.val.length ∨ out.log.live.val = Usize.max
  | .Ok p => ∃ v tr, answer = .hit v (last p) tr ∧ rel out p v ∧
      out.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens

abbrev NodeRel (src : Source) (out : Parser) (p : Parsed) (v : Node) : Prop :=
  v.span = specSpan p.span ∧ Means src out.arena p.id v

abbrev NodePost (src : Source) (s : Parser) (r : Outcome Parsed) (out : Parser)
    (answer : Reply Node) : Prop :=
  Post true (fun p => p.span.stop.val) (NodeRel src) s r out answer

abbrev NodeBodyPost (src : Source) (s : Parser) (r : Outcome Parsed) (out : Parser)
    (answer : Reply Node) : Prop :=
  Post false (fun p => p.span.stop.val) (NodeRel src) s r out answer

end seedbed_typescript.parser
