import Proofs.TypeScript.Parser.FullMeaning
import Proofs.TypeScript.Parser.FullHintNormalize
import Spec.TypeScript.Full.Body
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser.full

open Spec.TypeScript

def Extends (s out : Parser) : Prop :=
  out.mode = s.mode ∧ out.log.Valid ∧ s.nodes.val <+: out.nodes.val ∧
  s.log.entries <+: out.log.entries

theorem Extends.refl {s : Parser} (h : s.log.Valid) : Extends s s :=
  ⟨rfl, h, by simp, by simp⟩

theorem Extends.trans {s t out : Parser} (h : Extends s t) (h' : Extends t out) : Extends s out :=
  ⟨h'.1.trans h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

def FailurePost {B : Type} (s out : Parser) (e : error.ParseError)
    (answer : Initial.Reply B) : Prop :=
  match e with
  | .Miss => out.log.entries = s.log.entries ∧ answer = .fail .miss
  | .Lexical err => answer = .fail (.lexical (specLexError err))
  | .SyntaxError offset => answer = .fail (.syntaxError offset.val)
  | .Exhausted => answer = .fail .exhausted
  | .TooLarge => U32.max < out.nodes.val.length ∨ Usize.max ≤ out.log.slots.val.length

def HitPost {B : Type} (s out : Parser) (rel : B → Nat → Prop)
    (answer : Initial.Reply B) : Prop :=
  ∃ v stop tr, answer = .hit v stop tr ∧ rel v stop ∧
    seedbed_typescript.trace.view out.log.entries = seedbed_typescript.trace.view s.log.entries ++ tr.observed

def Post {A B : Type} (rel : Parser → A → B → Nat → Prop) (s : Parser)
    (r : core.result.Result A error.ParseError) (out : Parser) (answer : Initial.Reply B) : Prop :=
  Extends s out ∧
  match r with
  | .Err e => FailurePost s out e answer
  | .Ok p => HitPost s out (rel out p) answer

def NodeRel (src : Source) (out : Parser) (p : Parsed) (v : Full.Node) (stop : Nat) : Prop :=
  stop = p.span.stop.val ∧ v.span = specSpan p.span ∧ Means src out p.id v

abbrev NodePost (src : Source) := Post (NodeRel src)

def AtRel (src : Source) (out : Parser) (p : Parsed × Usize) (v : Full.Node) (stop : Nat) : Prop :=
  stop = p.2.val ∧ NodeRel src out p.1 v p.1.span.stop.val

abbrev AtPost (src : Source) := Post (AtRel src)

theorem NodeRel.grow {src : Source} {s out : Parser} {p : Parsed} {v : Full.Node} {stop : Nat}
    (h : NodeRel src s p v stop) (hp : Extends s out) : NodeRel src out p v stop :=
  ⟨h.1, h.2.1, h.2.2.grow hp.2.2.1⟩

theorem Extends.append_log {s : Parser} {log : trace.Trace} {x : token.Token}
    (h : log.Valid) (ht : log.entries = s.log.entries ++ [trace.blank x]) :
    Extends s { s with log } := by
  refine ⟨rfl, h, by simp, ?_⟩
  change s.log.entries <+: log.entries
  rw [ht]
  exact List.prefix_append ..

theorem Post.retry {A B : Type} {rel : Parser → A → B → Nat → Prop} {s t out : Parser}
    {r : core.result.Result A error.ParseError} {answer : Initial.Reply B}
    (ext : Extends s t) (tokens : t.log.entries = s.log.entries)
    (post : Post rel t r out answer) : Post rel s r out answer := by
  obtain ⟨grow, result⟩ := post
  refine ⟨ext.trans grow, ?_⟩
  cases r with
  | Err e =>
    cases e
    case Miss => exact ⟨result.1.trans tokens, result.2⟩
    all_goals exact result
  | Ok p =>
    obtain ⟨v, stop, tr, hit, rel, trace⟩ := result
    exact ⟨v, stop, tr, hit, rel, by rw [← tokens]; exact trace⟩

end seedbed_typescript.parser.full
