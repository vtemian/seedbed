import Spec.TypeScript.Full.DeclarationTerminal
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

def declarationWalk (src : Source) (ctx : Context) (pos : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match scan src pos .normal ctx.mode with
    | .error _ => false
    | .ok word =>
      if NameRole.property.accepts word.kind then
        match scan src word.span.stop .normal ctx.mode with
        | .error _ => false
        | .ok next =>
          if declarationPrefixStep word next then declarationWalk src ctx word.span.stop fuel
          else declarationTerminal src ctx pos word next
      else false

def declarationAhead (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok t => if t.kind = .at then true else declarationWalk src ctx pos (src.length - pos + 1)

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat}
  {r : Rule} {word : Token}

private theorem declarationNonword (hs : scan src pos .normal ctx.mode = .ok word)
    (hp : NameRole.property.accepts word.kind = false) :
    eval (owner := r) src call ctx pos declarationLead = .fail .miss := by
  have ne {k : TokenKind} (accept : NameRole.property.accepts k = true) : word.kind ≠ k :=
    fun eq => by rw [eq, accept] at hp; contradiction
  have h0 : word.kind ≠ .kwFunction := ne (by decide +kernel)
  have h1 : word.kind ≠ .kwClass := ne (by decide +kernel)
  have h2 : word.kind ≠ .kwType := ne (by decide +kernel)
  have h3 : word.kind ≠ .kwInterface := ne (by decide +kernel)
  have h4 : word.kind ≠ .kwDeclare := ne (by decide +kernel)
  have h5 : word.kind ≠ .kwExport := ne (by decide +kernel)
  have h6 : word.kind ≠ .kwEnum := ne (by decide +kernel)
  have h7 : word.kind ≠ .kwConst := ne (by decide +kernel)
  have h8 : word.kind ≠ .kwModule := ne (by decide +kernel)
  have h9 : word.kind ≠ .kwNamespace := ne (by decide +kernel)
  have h10 : word.kind ≠ .kwGlobal := ne (by decide +kernel)
  have h11 : word.kind ≠ .kwImport := ne (by decide +kernel)
  have h12 : word.kind ≠ .kwVar := ne (by decide +kernel)
  have h13 : word.kind ≠ .kwLet := ne (by decide +kernel)
  have h14 : word.kind ≠ .kwUsing := ne (by decide +kernel)
  have h15 : word.kind ≠ .kwAwait := ne (by decide +kernel)
  have vars := variableLeadMiss (r := r) (call := call) hs
    (by simp [variableKeyword, h12, h13, h7, h14, h15])
  simp [declarationLead, vars, eval, tok, hs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private def afterPrefix (src : Source) (call : Call Value) (ctx : Context)
    (r : Rule) (start : Nat) : Reply (List Token) → Reply Unit
  | .fail why => .fail why.speculate
  | .hit _ pos _ => lookReply start (eval (owner := r) src call ctx pos declarationLead)

private theorem prefixGather (fuel : Nat) (bound : src.length - pos < fuel) :
    afterPrefix src call ctx r start
      (gather (fun p => eval (owner := r) src call ctx p declarationPrefix) pos fuel) =
      declarationCheck start (declarationWalk src ctx pos fuel) := by
  induction fuel generalizing pos with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ fuel recur =>
    rw [gather, declarationWalk]
    cases hs : scan src pos .normal ctx.mode with
    | error e =>
      have bad : eval (owner := r) src call ctx pos declarationPrefix =
          .fail (.lexical e) := by simp [declarationPrefix, eval, hs]
      rw [bad]
      rfl
    | ok word =>
      cases hp : NameRole.property.accepts word.kind with
      | false =>
        have skip : eval (owner := r) src call ctx pos declarationPrefix = .fail .miss := by
          simp [declarationPrefix, eval, hs, hp]
        rw [skip, afterPrefix, declarationNonword hs hp]
        simp [hp, lookReply, declarationCheck, Failure.speculate]
      | true =>
        have ne := NameRole.accepts_ne_eof hp
        cases hn : scan src word.span.stop .normal ctx.mode with
        | error e =>
          have bad : eval (owner := r) src call ctx pos declarationPrefix = .fail (.lexical e) := by
            simp [declarationPrefix, eval, hs, hp, ne, jsxEscape, hn]
          rw [bad]
          simp [hp, hn, afterPrefix, Failure.speculate, declarationCheck]
        | ok next =>
          cases step : declarationPrefixStep word next with
          | false =>
            have skip : eval (owner := r) src call ctx pos declarationPrefix = .fail .miss := by
              simp [declarationPrefix, eval, hs, hp, ne, jsxEscape, hn, step]
            rw [skip, afterPrefix, declarationTerminal_eq hs hn]
            simp [hp, hn, step]
          | true =>
            have hit : eval (owner := r) src call ctx pos declarationPrefix =
                .hit word word.span.stop {tokens := [word]} := by
              simp [declarationPrefix, eval, hs, hp, ne, jsxEscape, hn, step, Derivation.append]
            have lt := (scan_valid hs).2.2 ne
            have hi := (scan_valid hs).1.1.bounds.2
            have rest : src.length - word.span.stop < fuel :=
              Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt hi) lt) (Nat.le_of_lt_succ bound)
            have ih := recur rest
            simp only [hit, ite_eq_right (Nat.not_le.mpr lt), hp, hn, step, ↓reduceIte]
            rw [← ih]
            cases gather (fun p => eval (owner := r) src call ctx p declarationPrefix)
              word.span.stop fuel <;> rfl

private theorem prefixFinish (prefixes : Reply (List Token)) :
    lookReply start (bindReply (bindReply prefixes (fun ds p =>
      bindReply (eval (owner := r) src call ctx p declarationLead) fun t q => .hit (ds, t) q {}))
      fun pair q => .hit pair.2 q {}) = afterPrefix src call ctx r start prefixes := by
  cases prefixes with
  | fail => rfl
  | hit ds p tr =>
    simp only [afterPrefix, bindReply]
    cases eval (owner := r) src call ctx p declarationLead <;> rfl

theorem eval_declarationStart :
    eval (owner := r) src call ctx pos declarationStart =
      declarationCheck pos (declarationAhead src ctx pos) := by
  rw [declarationStart, eval_look, eval_choice, eval_importToken (by decide : TokenKind.at ≠ .eof),
    importToken, declarationAhead]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok word =>
    by_cases atSign : word.kind = .at
    · simp [atSign, choiceReply, declarationCheck, lookReply]
    · simp only [ite_eq_right atSign, choiceReply, eval_map, eval_seq, eval_many]
      rw [prefixFinish, prefixGather _ (Nat.lt_succ_self _)]

end Spec.TypeScript.Full
