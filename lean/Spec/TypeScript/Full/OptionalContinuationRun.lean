import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.OptionalSuffixRun
import Spec.TypeScript.Full.ChainContinuationEval

namespace Spec.TypeScript.Full

open Initial

def optionalBang (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Suffix :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .bang ∧ t.precedingLineBreak = false then
      .hit ⟨.nonNull, t.span.stop⟩ t.span.stop
        ⟨[t], [⟨.optional_chain, "non_null", pos, t.span.stop⟩]⟩
    else .fail .miss

def optionalPush (bangs : List Suffix) : Reply Access → Reply (List Suffix)
  | .fail why => .fail why
  | .hit a stop tr => .hit (bangs ++ [⟨a, stop⟩]) stop tr

def optionalBangs (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) :
    Reply (List Suffix) :=
  bindReply (gather (optionalBang src ctx) pos (src.bytes.length - pos + 1)) fun bangs q =>
    optionalPush bangs (optionalAction src ctx call q .member)

def optionalContinuation (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) :
    Reply (List Suffix) :=
  choiceReply (optionalPush [] (optionalAction src ctx call pos .tagged))
    (optionalBangs src ctx call pos)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

private theorem mark_choice {α : Type} (label : String) (a b : Reply α) :
    markReply .optional_chain label pos (choiceReply a b) =
      choiceReply (markReply .optional_chain label pos a) (markReply .optional_chain label pos b) := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem eval_chainTagged :
    Doc.eval src.entry src.bytes call ctx pos chainTagged = optionalAction src ctx call pos .tagged := by
  rw [chainTagged, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_choice, mark_choice,
    eval_optionalMap (src := src), Doc.eval_ref, eval_genericTag (src := src)]
  rfl

private theorem eval_memberProperty :
    Doc.eval (owner := .optional_chain) src.entry src.bytes call ctx pos (.tag ⟨"property", by decide⟩
      (.map Prod.snd (.seq (tok .dot) (chainProperty false src.language.typed)))) =
      optionalProperty src ctx call pos .member := by
  rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, tok, Doc.eval, optionalProperty]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .dot
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, eval_optionalName (src := src)]
      cases optionalName src ctx call t.span.stop false <;> rfl
    · simp [hk, markReply]

private theorem optional_assoc (a b c : Reply Access) :
    choiceReply (choiceReply a b) c = choiceReply a (choiceReply b c) := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem eval_chainMember :
    Doc.eval src.entry src.bytes call ctx pos (chainMember src.language.typed) =
      optionalAction src ctx call pos .member := by
  rw [chainMember, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_choice, mark_choice,
    plainCall, eval_optionalMap (src := src), Doc.eval_ref, eval_genericCall (src := src), Doc.eval_choice, eval_memberProperty (src := src),
    elementSuffix, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, Doc.eval, Doc.eval]
  rw [optional_assoc]
  unfold optionalAction optionalCall optionalChild optionalTyped optionalFallback optionalMemberEnd
  cases ctx.flags.decorator with
  | true => rfl
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Doc.eval_ref]
    cases call .element_access ctx pos <;> simp [optionalChild, OptionalSite.rule, optionalMap, Derivation.append]

theorem eval_chainBang :
    Doc.eval src.entry src.bytes call ctx pos chainBang = optionalBang src ctx pos := by
  rw [chainBang, takenSuffix, Doc.eval, Doc.eval, nonNullSuffix, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval, postfixToken, Doc.eval, tok, Doc.eval, optionalBang]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .bang
    · have he : t.kind ≠ .eof := by rw [hk]; decide
      simp only [ite_eq_left (And.intro hk he)]
      cases t.precedingLineBreak <;> simp [hk, markReply, Doc.eval_here, Derivation.append]
    · simp [hk, markReply]

private theorem eval_takenChain (body : Body .optional_chain Access) :
    Doc.eval src.entry src.bytes call ctx pos (takenSuffix body) =
      match Doc.eval src.entry src.bytes call ctx pos body with
      | .fail why => .fail why
      | .hit a stop tr => .hit ⟨a, stop⟩ stop tr := by
  rw [takenSuffix, Doc.eval, Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos body <;> simp [Doc.eval_here, Derivation.append]

theorem eval_chainContinuation :
    Doc.eval src.entry src.bytes call ctx pos (chainContinuation src.language.typed) =
      optionalContinuation src ctx call pos := by
  rw [chainContinuation, Doc.eval_choice, Doc.eval, eval_takenChain (src := src), eval_chainTagged (src := src), Doc.eval,
    Doc.eval, Doc.eval_many, optionalContinuation, optionalBangs]
  have bangEq : ∀ q, Doc.eval src.entry src.bytes call ctx q (takenSuffix
      (nonNullSuffix (r := .optional_chain) ⟨"non_null", by decide⟩)) =
      optionalBang src ctx q := fun _ => eval_chainBang (src := src)
  simp only [bangEq]
  simp only [eval_takenChain (src := src), eval_chainMember (src := src)]
  cases optionalAction src ctx call pos .tagged with
  | hit => rfl
  | fail why =>
    cases why <;> try rfl
    cases gather (optionalBang src ctx) pos (src.bytes.length - pos + 1) with
    | fail => rfl
    | hit bangs q =>
      simp only [bindReply]
      cases optionalAction src ctx call q .member <;> rfl

end Spec.TypeScript.Full
