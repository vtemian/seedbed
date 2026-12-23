import Spec.TypeScript.Full.Rules.Modifier
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial

def sameLineAhead (src : Source) (pos : Nat) (mode : Mode) (kind : TokenKind) : Bool :=
  match scan src pos .normal mode with
  | .error _ => false
  | .ok t => !t.precedingLineBreak && t.kind == kind

def isDefaultTarget (kind : TokenKind) : Bool :=
  kind == .kwClass || kind == .kwFunction || kind == .kwInterface || kind == .at

def defaultAhead (src : Source) (pos : Nat) (mode : Mode) : Bool :=
  match scan src pos .normal mode with
  | .error _ => false
  | .ok t =>
    if t.kind = .kwAbstract then sameLineAhead src t.span.stop mode .kwClass
    else if t.kind = .kwAsync then sameLineAhead src t.span.stop mode .kwFunction
    else isDefaultTarget t.kind

def exportAhead (src : Source) (pos : Nat) (mode : Mode) : Bool :=
  match scan src pos .normal mode with
  | .error _ => false
  | .ok t =>
    if t.kind = .kwDefault then defaultAhead src t.span.stop mode
    else if t.kind = .kwType then
      match scan src t.span.stop .normal mode with
      | .error _ => false
      | .ok next => canFollowExport next
    else canFollowExport t

def modifierAhead (src : Source) (ctx : Context) (pos : Nat) (k : TokenKind) : Bool :=
  if k = .kwDefault then defaultAhead src pos ctx.mode
  else if k = .kwExport then exportAhead src pos ctx.mode
  else
    match scan src pos .normal ctx.mode with
    | .error _ => false
    | .ok t =>
      if k = .kwConst then constFollows ctx t
      else if k = .kwStatic then
        canFollowModifier t && !(ctx.flags.stopAtStaticBlock && t.kind == .leftBrace)
      else !t.precedingLineBreak && canFollowModifier t

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

private def sees (test : Context → Token → Bool) : Body .modifier Unit :=
  .map (fun _ => ()) (.guard test (.peek .normal))

private def afterWord (k : TokenKind) (a : Body .modifier Unit) : Body .modifier Unit :=
  .map Prod.snd (.seq (tok k) a)

private theorem sees_ok (hs : scan src pos .normal ctx.mode = .ok t)
    (test : Context → Token → Bool) :
    eval src call ctx pos (sees test) = if test ctx t then .hit () pos {} else .fail .miss := by
  rw [sees, eval, eval, eval, hs]
  dsimp only
  cases test ctx t <;> rfl

private def acceptsAhead (start : Nat) (accept : Bool) : Reply Unit :=
  if accept then .hit () start {} else .fail .miss

private theorem look_sees (start : Nat) (test : Context → Token → Bool) :
    lookReply start (eval src call ctx pos (sees test)) =
      acceptsAhead start (match scan src pos .normal ctx.mode with
          | .error _ => false
          | .ok next => test ctx next) := by
  cases hs : scan src pos .normal ctx.mode with
  | error => rw [sees, eval, eval, eval, hs] <;> rfl
  | ok next =>
    rw [sees_ok hs]
    dsimp only
    cases test ctx next <;> rfl

private theorem afterWord_miss {k : TokenKind} (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind ≠ k) (a : Body .modifier Unit) :
    eval src call ctx pos (afterWord k a) = .fail .miss := by
  simp [afterWord, tok, eval, hs, hk]

private theorem look_afterWord {k : TokenKind} (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = k) (ne : k ≠ .eof) (start : Nat) (a : Body .modifier Unit) :
    lookReply start (eval src call ctx pos (afterWord k a)) =
      lookReply start (eval src call ctx t.span.stop a) := by
  rw [afterWord, eval, eval, tok, eval, hs]
  have hn : t.kind ≠ .eof := fun eq => ne (hk.symm.trans eq)
  simp only [ite_eq_left (And.intro hk hn)]
  cases eval src call ctx t.span.stop a <;> rfl

private theorem skipMiss (a : Reply Unit) : choiceReply (.fail .miss) a = a := rfl

private theorem trimMiss (a : Reply Unit) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

private theorem look_defaultFollow (start : Nat) :
    lookReply start (eval (owner := .modifier) src call ctx pos defaultFollow) =
      acceptsAhead start (defaultAhead src pos ctx.mode) := by
  change lookReply start (eval src call ctx pos
    (.choice (sees fun _ t => isDefaultTarget t.kind)
      (.choice (afterWord .kwAbstract (sees fun _ t => !t.precedingLineBreak && t.kind == .kwClass))
        (afterWord .kwAsync (sees fun _ t => !t.precedingLineBreak && t.kind == .kwFunction))))) = _
  rw [defaultAhead, eval_choice]
  cases hs : scan src pos .normal ctx.mode with
  | error => rw [sees, eval, eval, eval, hs] <;> rfl
  | ok first =>
    simp only [sees_ok hs, eval_choice]
    by_cases ha : first.kind = .kwAbstract
    · have h : isDefaultTarget first.kind ≠ true := by rw [ha]; decide
      have hn : first.kind ≠ .kwAsync := by simp [ha]
      rw [ite_eq_left ha, ite_eq_right h, skipMiss, afterWord_miss hs hn, trimMiss,
        look_afterWord hs ha (by decide), look_sees] <;> rfl
    rw [ite_eq_right ha, afterWord_miss hs ha, skipMiss]
    by_cases hf : first.kind = .kwAsync
    · have h : isDefaultTarget first.kind ≠ true := by rw [hf]; decide
      rw [ite_eq_left hf, ite_eq_right h, skipMiss, look_afterWord hs hf (by decide),
        look_sees] <;> rfl
    rw [ite_eq_right hf, afterWord_miss hs hf, trimMiss]
    cases isDefaultTarget first.kind <;> rfl

private theorem look_exportFollow (start : Nat) :
    lookReply start (eval src call ctx pos exportFollow) =
      acceptsAhead start (exportAhead src pos ctx.mode) := by
  change lookReply start (eval src call ctx pos
    (.choice (afterWord .kwDefault defaultFollow)
      (.choice (afterWord .kwType (sees fun _ t => canFollowExport t))
        (sees fun _ t => t.kind != .kwDefault && t.kind != .kwType && canFollowExport t)))) = _
  rw [exportAhead, eval_choice]
  cases hs : scan src pos .normal ctx.mode with
  | error => rw [afterWord, eval, eval, tok, eval, hs] <;> rfl
  | ok first =>
    simp only [eval_choice, sees_ok hs]
    by_cases hd : first.kind = .kwDefault
    · have hn : first.kind ≠ .kwType := by simp [hd]
      have h : (first.kind != .kwDefault && first.kind != .kwType && canFollowExport first) ≠ true :=
        by simp [hd]
      rw [ite_eq_left hd, ite_eq_right h, afterWord_miss hs hn, skipMiss, trimMiss,
        look_afterWord hs hd (by decide), look_defaultFollow]
    rw [ite_eq_right hd, afterWord_miss hs hd, skipMiss]
    by_cases ht : first.kind = .kwType
    · have h : (first.kind != .kwDefault && first.kind != .kwType && canFollowExport first) ≠ true :=
        by simp [ht]
      rw [ite_eq_left ht, ite_eq_right h, trimMiss, look_afterWord hs ht (by decide), look_sees]
    have h : (first.kind != .kwDefault && first.kind != .kwType && canFollowExport first) =
        canFollowExport first := by simp [hd, ht]
    rw [ite_eq_right ht, afterWord_miss hs ht, skipMiss, h]
    cases canFollowExport first <;> rfl

theorem eval_modifierFollow (k : TokenKind) :
    eval src call ctx pos (.look (modifierFollow k)) =
      if modifierAhead src ctx pos k then .hit () pos {} else .fail .miss := by
  rw [eval_look, modifierAhead]
  by_cases hd : k = .kwDefault
  · rw [ite_eq_left hd, hd]
    exact look_defaultFollow pos
  rw [ite_eq_right hd]
  by_cases he : k = .kwExport
  · rw [ite_eq_left he, he]
    exact look_exportFollow pos
  rw [ite_eq_right he]
  have form : modifierFollow k = sees (fun c t =>
      if k = .kwConst then constFollows c t
      else if k = .kwStatic then
        canFollowModifier t && !(c.flags.stopAtStaticBlock && t.kind == .leftBrace)
      else !t.precedingLineBreak && canFollowModifier t) := by
    by_cases hc : k = .kwConst
    · subst k; rfl
    by_cases hs : k = .kwStatic
    · subst k; rfl
    simp only [ite_eq_right hc, ite_eq_right hs]
    unfold modifierFollow
    split <;> first | contradiction | rfl
  rw [form, look_sees] <;> rfl

end Spec.TypeScript.Full
