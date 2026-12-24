import Spec.TypeScript.Full.JsxMemberRun
import Spec.TypeScript.Full.ReadJsxWord
import Spec.TypeScript.Full.ReadQualifiedRun
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ReadProgress

namespace Spec.TypeScript.Full.Read

open Initial

def jsxMemberProperty (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.flags.fixed || t.flags.braced || !propertyWord t then .fail (.syntaxError t.span.start)
    else
      match cutReply pos (Read.run grammar src d .property_access ctx pos) with
      | .fail reason => .fail reason
      | .hit name stop tr =>
        if t.kind == .privateIdentifier then .fail (.syntaxError name.span.stop)
        else .hit name stop tr

def jsxMemberSuffix (src : Input) (ctx : Context) (d : Nat) (dot : Token) : Reply Node :=
  prependReply { tokens := [dot] } (jsxMemberProperty src ctx dot.span.stop d)

def jsxMemberPartReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match jsxMemberDot (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) with
  | .fail reason => .fail reason
  | .hit dot _ _ => jsxMemberSuffix src ctx d dot

def jsxMemberRest (src : Input) (ctx : Context) (pos d : Nat) (head : Node) (fuel : Nat) :
    Reply Node :=
  match gather (fun q => jsxMemberPartReply src ctx q d) pos fuel with
  | .fail reason => .fail reason
  | .hit names stop tr => .hit (names.foldl (Node.jsxMember ctx) head) stop tr

def jsxMemberStart (src : Input) (ctx : Context) (pos d : Nat) (base : Token) :
    Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit head next first =>
    markReply .jsx_member_name "dot" pos
      (prependReply ⟨base :: first.tokens, first.marks⟩
        (jsxMemberRest src ctx next d head (src.length - next + 1)))

def jsxMemberNameReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  if ctx.mode = .tsx then
    match jsxWordReply false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag) with
    | .fail reason => .fail reason
    | .hit base _ _ =>
      jsxMemberStart src ctx pos d base
        (jsxMemberStep ctx (.jsxBase ctx base) (jsxMemberPartReply src ctx base.span.stop d))
  else .fail .miss

variable {src : Input} {ctx : Context} {pos d stop fuel : Nat} {t : Token}
  {head value : Node} {tr : Derivation}

theorem jsxMemberProperty_committed : jsxMemberProperty src ctx pos d ≠ .fail .miss := by
  unfold jsxMemberProperty
  split
  · simp
  next _ _ =>
    split
    · simp
    cases Read.run grammar src d .property_access ctx pos with
    | fail reason => cases reason <;> simp [cutReply]
    | hit =>
      simp only [cutReply]
      split <;> simp

theorem jsxMemberProperty_hit (hit : jsxMemberProperty src ctx pos d = .hit value stop tr) :
    Read.run grammar src d .property_access ctx pos = .hit value stop tr := by
  unfold jsxMemberProperty at hit
  split at hit
  · contradiction
  split at hit
  · contradiction
  cases h : Read.run grammar src d .property_access ctx pos with
  | fail reason => cases reason <;> simp [h, cutReply] at hit
  | hit =>
    simp only [h, cutReply] at hit
    split at hit
    · contradiction
    · exact hit

theorem eval_jsxMemberPart (d : Nat) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxMemberPart = jsxMemberPartReply src ctx pos d := by
  rw [jsxMemberPart, Doc.eval, Doc.eval, tok, Doc.eval, jsxMemberPartReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok dot =>
    by_cases hd : dot.kind = .dot
    case neg => simp [hd, jsxMemberDot]
    have hn : dot.kind ≠ .eof := by rw [hd]; decide
    simp only [ite_eq_left (And.intro hd hn), jsxMemberDot, ite_eq_left hd,
      jsxMemberSuffix, jsxMemberProperty]
    rw [Doc.eval_cut, Doc.eval, Doc.eval, Doc.eval]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal with
    | error => rfl
    | ok word =>
      dsimp only
      cases (word.flags.fixed || word.flags.braced || !propertyWord word)
      case true => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, Doc.eval]
      cases hit : Read.run grammar src d .property_access ctx dot.span.stop with
      | fail reason => cases reason <;> rfl
      | hit name stop tr =>
        simp only [cutReply, Read.propertyAccess_private (src := src) (ctx := ctx) hs hit]
        cases (word.kind == .privateIdentifier) <;> rfl

theorem jsxMemberPart_progress (hit : jsxMemberPartReply src ctx pos d = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold jsxMemberPartReply at hit
  cases got : jsxMemberDot (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) with
  | fail => rw [got] at hit; cases hit
  | hit dot _ _ =>
    rw [got] at hit
    obtain ⟨hs, hd, _, _⟩ := jsxMemberDot_hit got
    have first := Read.scan_progress (src := src) hs (by simp [hd])
    dsimp only [jsxMemberSuffix] at hit
    cases hv : jsxMemberProperty src ctx dot.span.stop d with
    | fail => rw [hv] at hit; cases hit
    | hit =>
      rw [hv] at hit
      cases hit
      have rest := Read.run_progress grammar_checked (r := .property_access) rfl first.2
        (jsxMemberProperty_hit hv)
      exact ⟨Nat.lt_trans first.1 rest.1, rest.2⟩

theorem jsxMemberStep_progress
    (hit : jsxMemberStep ctx head (jsxMemberPartReply src ctx pos d) = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  cases h : jsxMemberPartReply src ctx pos d with
  | fail => rw [h] at hit; cases hit
  | hit =>
    rw [h] at hit
    cases hit
    exact jsxMemberPart_progress h

theorem jsxMemberPart_remaining (bound : src.length - pos < fuel + 1)
    (hit : jsxMemberStep ctx head (jsxMemberPartReply src ctx pos d) = .hit value stop tr) :
    src.length - stop < fuel := by
  obtain ⟨lt, le⟩ := jsxMemberStep_progress hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

theorem jsxMemberRest_succ (fuel : Nat) :
    jsxMemberRest src ctx pos d head (fuel + 1) =
      match jsxMemberStep ctx head (jsxMemberPartReply src ctx pos d) with
      | .fail .miss => .hit head pos {}
      | .fail reason => .fail reason
      | .hit value next first =>
        prependReply first (jsxMemberRest src ctx next d value fuel) := by
  rw [jsxMemberRest, gather]
  cases h : jsxMemberPartReply src ctx pos d with
  | fail reason => cases reason <;> rfl
  | hit name next first =>
    have progress := (jsxMemberPart_progress h).1
    simp only [ite_eq_right (Nat.not_le_of_lt progress), jsxMemberStep, jsxMemberRest]
    cases gather (fun q => jsxMemberPartReply src ctx q d) next fuel <;> rfl

theorem jsxMemberRest_committed : jsxMemberRest src ctx pos d head fuel ≠ .fail .miss := by
  induction fuel generalizing pos head with
  | zero => simp [jsxMemberRest, gather]
  | succ fuel ih =>
    rw [jsxMemberRest_succ]
    cases jsxMemberStep ctx head (jsxMemberPartReply src ctx pos d) with
    | fail reason => cases reason <;> simp
    | hit value next first =>
      dsimp only
      cases h : jsxMemberRest src ctx next d value fuel with
      | hit => simp [prependReply]
      | fail reason =>
        cases reason <;> simp [prependReply]
        exact ih (pos := next) (head := value) h

theorem run_jsx_member_name (d : Nat) :
    Read.run grammar src (d + 1) .jsx_member_name ctx pos = jsxMemberNameReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos jsxMemberName = _
  rw [jsxMemberName, Doc.eval_tag, jsxMemberNameReply]
  by_cases mode : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, mode]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode,
    Doc.eval_mapWithContext, Doc.eval, Read.eval_jsxIdentifier (src := src)]
  cases hs : jsxWordReply false (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag) with
  | fail => rfl
  | hit base q first =>
    obtain ⟨_, rfl, rfl⟩ := jsxWordReply_hit hs
    dsimp only
    rw [Doc.eval, Read.eval_jsxMemberPart (src := src)]
    cases jsxMemberPartReply src ctx base.span.stop d with
    | fail => rfl
    | hit name next tr =>
      simp only [Doc.eval_many, Read.eval_jsxMemberPart (src := src), jsxMemberStep,
        jsxMemberStart, jsxMemberRest, Input.length]
      cases gather (fun q => jsxMemberPartReply src ctx q d) next (src.bytes.length - next + 1) <;> rfl

end Spec.TypeScript.Full.Read
