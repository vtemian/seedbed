import Spec.TypeScript.Full.ReadCombinators
import Spec.TypeScript.Full.ModifierFollow

namespace Spec.TypeScript.Full.Read

open Initial

def sameLineAhead (src : Input) (pos : Nat) (mode : Mode) (kind : TokenKind) : Bool :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => !t.precedingLineBreak && t.kind == kind

def defaultAhead (src : Input) (pos : Nat) (mode : Mode) : Bool :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t =>
    if t.kind = .kwAbstract then sameLineAhead src t.span.stop mode .kwClass
    else if t.kind = .kwAsync then sameLineAhead src t.span.stop mode .kwFunction
    else isDefaultTarget t.kind

def exportAhead (src : Input) (pos : Nat) (mode : Mode) : Bool :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t =>
    if t.kind = .kwDefault then defaultAhead src t.span.stop mode
    else if t.kind = .kwType then
      match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes t.span.stop .normal with
      | .error _ => false
      | .ok next => canFollowExport next
    else canFollowExport t

def modifierAhead (src : Input) (ctx : Context) (pos : Nat) (k : TokenKind) : Bool :=
  if k = .kwDefault then defaultAhead src pos ctx.mode
  else if k = .kwExport then exportAhead src pos ctx.mode
  else
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error _ => false
    | .ok t =>
      if k = .kwConst then constFollows ctx t
      else if k = .kwStatic then
        canFollowModifier t && !(ctx.flags.stopAtStaticBlock && t.kind == .leftBrace)
      else !t.precedingLineBreak && canFollowModifier t

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

private def sees (test : Context → Token → Bool) : Body .modifier Unit :=
  .map (fun _ => ()) (.guard test (.peek .normal))

private def afterWord (k : TokenKind) (a : Body .modifier Unit) : Body .modifier Unit :=
  .map Prod.snd (.seq (tok k) a)

private theorem sees_ok (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (test : Context → Token → Bool) :
    Doc.eval src.entry src.bytes call ctx pos (sees test) = if test ctx t then .hit () pos {} else .fail .miss := by
  rw [sees, Doc.eval, Doc.eval, Doc.eval, hs]
  dsimp only
  cases test ctx t <;> rfl

private def acceptsAhead (start : Nat) (accept : Bool) : Reply Unit :=
  if accept then .hit () start {} else .fail .miss

private theorem look_sees (start : Nat) (test : Context → Token → Bool) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos (sees test)) =
      acceptsAhead start (match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
          | .error _ => false
          | .ok next => test ctx next) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rw [sees, Doc.eval, Doc.eval, Doc.eval, hs]; rfl
  | ok next =>
    rw [sees_ok (src := src) hs]
    dsimp only
    cases test ctx next <;> rfl

private theorem afterWord_miss {k : TokenKind} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind ≠ k) (a : Body .modifier Unit) :
    Doc.eval src.entry src.bytes call ctx pos (afterWord k a) = .fail .miss := by
  simp [afterWord, tok, Doc.eval, hs, hk]

private theorem look_afterWord {k : TokenKind} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hk : t.kind = k) (ne : k ≠ .eof) (start : Nat) (a : Body .modifier Unit) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos (afterWord k a)) =
      lookReply start (Doc.eval src.entry src.bytes call ctx t.span.stop a) := by
  rw [afterWord, Doc.eval, Doc.eval, tok, Doc.eval, hs]
  have hn : t.kind ≠ .eof := fun eq => ne (hk.symm.trans eq)
  simp only [ite_eq_left (And.intro hk hn)]
  cases Doc.eval src.entry src.bytes call ctx t.span.stop a <;> rfl

private theorem skipMiss (a : Reply Unit) : choiceReply (.fail .miss) a = a := rfl

private theorem trimMiss (a : Reply Unit) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail reason => cases reason <;> rfl

private theorem look_defaultFollow (start : Nat) :
    lookReply start (Doc.eval (owner := .modifier) src.entry src.bytes call ctx pos defaultFollow) =
      acceptsAhead start (defaultAhead src pos ctx.mode) := by
  change lookReply start (Doc.eval src.entry src.bytes call ctx pos
    (.choice (sees fun _ t => isDefaultTarget t.kind)
      (.choice (afterWord .kwAbstract (sees fun _ t => !t.precedingLineBreak && t.kind == .kwClass))
        (afterWord .kwAsync (sees fun _ t => !t.precedingLineBreak && t.kind == .kwFunction))))) = _
  rw [defaultAhead, Doc.eval_choice]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rw [sees, Doc.eval, Doc.eval, Doc.eval, hs]; rfl
  | ok first =>
    simp only [sees_ok (src := src) hs, Doc.eval_choice]
    by_cases ha : first.kind = .kwAbstract
    · have h : isDefaultTarget first.kind ≠ true := by rw [ha]; decide
      have hn : first.kind ≠ .kwAsync := by simp [ha]
      rw [ite_eq_left ha, ite_eq_right h, skipMiss, afterWord_miss (src := src) hs hn, trimMiss,
        look_afterWord (src := src) hs ha (by decide), look_sees (src := src)]; rfl
    rw [ite_eq_right ha, afterWord_miss (src := src) hs ha, skipMiss]
    by_cases hf : first.kind = .kwAsync
    · have h : isDefaultTarget first.kind ≠ true := by rw [hf]; decide
      rw [ite_eq_left hf, ite_eq_right h, skipMiss, look_afterWord (src := src) hs hf (by decide),
        look_sees (src := src)]; rfl
    rw [ite_eq_right hf, afterWord_miss (src := src) hs hf, trimMiss]
    cases isDefaultTarget first.kind <;> rfl

private theorem look_exportFollow (start : Nat) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos exportFollow) =
      acceptsAhead start (exportAhead src pos ctx.mode) := by
  change lookReply start (Doc.eval src.entry src.bytes call ctx pos
    (.choice (afterWord .kwDefault defaultFollow)
      (.choice (afterWord .kwType (sees fun _ t => canFollowExport t))
        (sees fun _ t => t.kind != .kwDefault && t.kind != .kwType && canFollowExport t)))) = _
  rw [exportAhead, Doc.eval_choice]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rw [afterWord, Doc.eval, Doc.eval, tok, Doc.eval, hs]; rfl
  | ok first =>
    simp only [Doc.eval_choice, sees_ok (src := src) hs]
    by_cases hd : first.kind = .kwDefault
    · have hn : first.kind ≠ .kwType := by simp [hd]
      have h : (first.kind != .kwDefault && first.kind != .kwType && canFollowExport first) ≠ true :=
        by simp [hd]
      rw [ite_eq_left hd, ite_eq_right h, afterWord_miss (src := src) hs hn, skipMiss, trimMiss,
        look_afterWord (src := src) hs hd (by decide), look_defaultFollow (src := src)]
    rw [ite_eq_right hd, afterWord_miss (src := src) hs hd, skipMiss]
    by_cases ht : first.kind = .kwType
    · have h : (first.kind != .kwDefault && first.kind != .kwType && canFollowExport first) ≠ true :=
        by simp [ht]
      rw [ite_eq_left ht, ite_eq_right h, trimMiss, look_afterWord (src := src) hs ht (by decide), look_sees (src := src)]
    have h : (first.kind != .kwDefault && first.kind != .kwType && canFollowExport first) =
        canFollowExport first := by simp [hd, ht]
    rw [ite_eq_right ht, afterWord_miss (src := src) hs ht, skipMiss, h]
    cases canFollowExport first <;> rfl

theorem eval_modifierFollow (k : TokenKind) :
    Doc.eval src.entry src.bytes call ctx pos (.look (modifierFollow k)) =
      if modifierAhead src ctx pos k then .hit () pos {} else .fail .miss := by
  rw [Doc.eval_look, modifierAhead]
  by_cases hd : k = .kwDefault
  · rw [ite_eq_left hd, hd]
    exact look_defaultFollow (src := src) pos
  rw [ite_eq_right hd]
  by_cases he : k = .kwExport
  · rw [ite_eq_left he, he]
    exact look_exportFollow (src := src) pos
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
  rw [form, look_sees (src := src)]; rfl

theorem defaultAhead_none (bytes : Source) (p : Nat) (mode : Mode) :
    defaultAhead ⟨bytes, none, .typescript⟩ p mode = Full.defaultAhead bytes p mode := by
  simp only [defaultAhead, Full.defaultAhead, sameLineAhead, Full.sameLineAhead, Doc.scan_plain]
  rfl

end Spec.TypeScript.Full.Read
