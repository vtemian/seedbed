import Spec.TypeScript.Full.JsxWordEval
import Spec.TypeScript.Full.QualifiedRun
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

def jsxMemberDot : ScanResult → Reply Token
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .dot then .hit t t.span.stop { tokens := [t] }
    else .fail .miss

def jsxMemberProperty (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.flags.fixed || t.flags.braced || !propertyWord t then .fail (.syntaxError t.span.start)
    else
      match cutReply pos (run grammar src d .property_access ctx pos) with
      | .fail reason => .fail reason
      | .hit name stop tr =>
        if t.kind == .privateIdentifier then .fail (.syntaxError name.span.stop)
        else .hit name stop tr

def jsxMemberPrepend (first : Derivation) : Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit value stop rest => .hit value stop (first.append rest)

def jsxMemberSuffix (src : Source) (ctx : Context) (d : Nat) (dot : Token) : Reply Node :=
  jsxMemberPrepend { tokens := [dot] } (jsxMemberProperty src ctx dot.span.stop d)

def jsxMemberPartReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match jsxMemberDot (scan src pos .normal ctx.mode) with
  | .fail reason => .fail reason
  | .hit dot _ _ => jsxMemberSuffix src ctx d dot

def jsxMemberStep (ctx : Context) (head : Node) : Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit name stop tr => .hit (Node.jsxMember ctx head name) stop tr

def jsxMemberRest (src : Source) (ctx : Context) (pos d : Nat) (head : Node) (fuel : Nat) :
    Reply Node :=
  match gather (fun q => jsxMemberPartReply src ctx q d) pos fuel with
  | .fail reason => .fail reason
  | .hit names stop tr => .hit (names.foldl (Node.jsxMember ctx) head) stop tr

def jsxMemberStart (src : Source) (ctx : Context) (pos d : Nat) (base : Token) :
    Reply Node → Reply Node
  | .fail reason => .fail reason
  | .hit head next first =>
    markReply .jsx_member_name "dot" pos
      (jsxMemberPrepend ⟨base :: first.tokens, first.marks⟩
        (jsxMemberRest src ctx next d head (src.length - next + 1)))

def jsxMemberNameReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  if ctx.mode = .tsx then
    match jsxWordReply false (scan src pos .jsxTag ctx.mode) with
    | .fail reason => .fail reason
    | .hit base _ _ =>
      jsxMemberStart src ctx pos d base
        (jsxMemberStep ctx (.jsxBase ctx base) (jsxMemberPartReply src ctx base.span.stop d))
  else .fail .miss

variable {src : Source} {ctx : Context} {pos d stop fuel : Nat} {t : Token}
  {head value : Node} {tr : Derivation}

theorem jsxMemberDot_hit {item : ScanResult}
    (hit : jsxMemberDot item = .hit t stop tr) :
    item = .ok t ∧ t.kind = .dot ∧ stop = t.span.stop ∧ tr = { tokens := [t] } := by
  cases item with
  | error => cases hit
  | ok x =>
    rw [jsxMemberDot] at hit
    split at hit
    next hd => cases hit; exact ⟨rfl, hd, rfl, rfl⟩
    · contradiction

theorem jsxMemberProperty_committed : jsxMemberProperty src ctx pos d ≠ .fail .miss := by
  unfold jsxMemberProperty
  split
  · simp
  next _ _ =>
    split
    · simp
    cases run grammar src d .property_access ctx pos with
    | fail reason => cases reason <;> simp [cutReply]
    | hit =>
      simp only [cutReply]
      split <;> simp

theorem jsxMemberProperty_hit (hit : jsxMemberProperty src ctx pos d = .hit value stop tr) :
    run grammar src d .property_access ctx pos = .hit value stop tr := by
  unfold jsxMemberProperty at hit
  split at hit
  · contradiction
  split at hit
  · contradiction
  cases h : run grammar src d .property_access ctx pos with
  | fail reason => cases reason <;> simp [h, cutReply] at hit
  | hit =>
    simp only [h, cutReply] at hit
    split at hit
    · contradiction
    · exact hit

theorem eval_jsxMemberPart (d : Nat) :
    eval src (run grammar src d) ctx pos jsxMemberPart = jsxMemberPartReply src ctx pos d := by
  rw [jsxMemberPart, eval, eval, tok, eval, jsxMemberPartReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok dot =>
    by_cases hd : dot.kind = .dot
    case neg => simp [hd, jsxMemberDot]
    have hn : dot.kind ≠ .eof := by rw [hd]; decide
    simp only [ite_eq_left (And.intro hd hn), jsxMemberDot, ite_eq_left hd,
      jsxMemberSuffix, jsxMemberProperty]
    rw [eval_cut, eval, eval, eval]
    cases hs : scan src dot.span.stop .normal ctx.mode with
    | error => rfl
    | ok word =>
      cases (word.flags.fixed || word.flags.braced || !propertyWord word)
      case true => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, eval]
      cases hit : run grammar src d .property_access ctx dot.span.stop with
      | fail reason => cases reason <;> rfl
      | hit name stop tr =>
        simp only [cutReply, propertyAccess_private hs hit]
        cases (word.kind == .privateIdentifier) <;> rfl

theorem jsxMemberPart_progress (hit : jsxMemberPartReply src ctx pos d = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  rw [← eval_jsxMemberPart] at hit
  obtain ⟨_, dot, _, _, hs, hd, _, _, _, h, _⟩ := jsxMemberPart_hit hit
  have first := scan_progress hs (by simp [hd])
  have rest := Ranks.run_progress grammar_checked (r := .property_access) rfl first.2 h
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
        jsxMemberPrepend first (jsxMemberRest src ctx next d value fuel) := by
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
      | hit => simp [jsxMemberPrepend]
      | fail reason =>
        cases reason <;> simp [jsxMemberPrepend]
        exact ih (pos := next) (head := value) h

theorem run_jsx_member_name (d : Nat) :
    run grammar src (d + 1) .jsx_member_name ctx pos = jsxMemberNameReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos jsxMemberName = _
  rw [jsxMemberName, eval_tag, jsxMemberNameReply]
  by_cases mode : ctx.mode = .tsx
  case neg => simp [enabled, Rule.alts, group, mode]
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, mode]), ite_eq_left mode,
    eval_mapWithContext, eval, eval_jsxIdentifier]
  cases hs : jsxWordReply false (scan src pos .jsxTag ctx.mode) with
  | fail => rfl
  | hit base q first =>
    obtain ⟨_, rfl, rfl⟩ := jsxWordReply_hit hs
    dsimp only
    rw [eval, eval_jsxMemberPart]
    cases jsxMemberPartReply src ctx base.span.stop d with
    | fail => rfl
    | hit name next tr =>
      simp only [eval_many, eval_jsxMemberPart, jsxMemberStep, jsxMemberStart, jsxMemberRest]
      cases gather (fun q => jsxMemberPartReply src ctx q d) next (src.length - next + 1) <;> rfl

end Spec.TypeScript.Full
