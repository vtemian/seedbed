import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ExpressionEval
import Spec.TypeScript.Full.TypeReplayEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {r : Rule} {label : Alternative r} {optional : Bool} {tr : Derivation}

theorem instantiationSuffix_hit {src : Read.Input} {action : Access} :
    Doc.eval src.entry src.bytes call ctx pos (instantiationSuffix label optional) = .hit action stop tr ↔
      enabled r label ctx = true ∧ ∃ args inner,
        call .type_arguments_in_expression ctx pos = .hit args stop inner ∧
        Doc.eval src.entry src.bytes call ctx stop (followingProperty (r := r) optional) = .fail .miss ∧
        action = .instantiation args.items ∧
        tr = { inner with marks := ⟨r, label.val, pos, stop⟩ :: inner.marks } := by
  rw [instantiationSuffix, Doc.eval_tag_hit]
  constructor
  · rintro ⟨active, _, h, rfl⟩
    obtain ⟨⟨args, property⟩, hv, rfl⟩ := Doc.eval_map_hit.mp h
    obtain ⟨hs, hi⟩ := Doc.eval_validate_hit.mp hv
    cases property with
    | some => contradiction
    | none =>
      obtain ⟨_, inner, _, ha, hp, rfl⟩ := Doc.eval_seq_hit.mp hs
      obtain ⟨miss, rfl, rfl⟩ := Doc.eval_opt_none.mp hp
      exact ⟨active, args, inner, expressionArguments_hit.mp ha, miss, rfl,
        by simp [Derivation.append]⟩
  · rintro ⟨active, args, inner, ha, miss, rfl, rfl⟩
    refine ⟨active, inner.append {}, Doc.eval_map_hit.mpr ⟨(args, none), ?_, rfl⟩, ?_⟩
    · exact Doc.eval_validate_hit.mpr ⟨Doc.eval_seq_hit.mpr ⟨stop, inner, {},
        expressionArguments_hit.mpr ha, Doc.eval_opt_none.mpr ⟨miss, rfl, rfl⟩, rfl⟩, rfl⟩
    · simp [Derivation.append]

theorem followingProperty_hit {t : Token} {name : Node}
    (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .dot ∨ optional = true ∧ t.kind = .questionDot ∧ name.kind ≠ .privateIdentifier)
    (hn : call .property_access ctx t.span.stop = .hit name stop tr) :
    eval src call ctx pos (followingProperty (r := r) optional) = .hit () pos {} := by
  rcases hk with hd | ⟨rfl, hd, hname⟩
  · cases optional <;> simp [followingProperty, tok, eval, hs, hd, hn]
  · simp [followingProperty, tok, eval, hs, hd, hn, hname, Failure.speculate]

theorem followingProperty_constructor {t : Token}
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = .questionDot) :
    eval src call ctx pos (followingProperty (r := r) false) = .fail .miss := by
  simp [followingProperty, tok, eval, hs, hk, Failure.speculate]

theorem followingProperty_private {t : Token} {name : Node}
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = .questionDot)
    (hn : call .property_access ctx t.span.stop = .hit name stop tr)
    (hp : name.kind = .privateIdentifier) :
    eval src call ctx pos (followingProperty (r := r) true) = .fail .miss := by
  simp [followingProperty, tok, eval, hs, hk, hn, hp, Failure.speculate]

theorem instantiationSuffix_error {src : Read.Input} {args : Delimited}
    (active : enabled r label ctx = true)
    (ha : call .type_arguments_in_expression ctx pos = .hit args stop tr)
    (hp : Doc.eval src.entry src.bytes call ctx stop (followingProperty (r := r) optional) = .hit () stop {}) :
    Doc.eval src.entry src.bytes call ctx pos (instantiationSuffix label optional) =
      .fail (.syntaxError args.span.start) := by
  have hit := (expressionArguments_hit (r := r) (src := src)).mpr ha
  rw [instantiationSuffix, Doc.eval_tag, ite_eq_left active, Doc.eval, Doc.eval, Doc.eval, hit]
  simp [Doc.eval_opt, hp, markReply, optReply]

end Spec.TypeScript.Full
