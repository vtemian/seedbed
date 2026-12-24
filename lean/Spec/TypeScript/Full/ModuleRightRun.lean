import Spec.TypeScript.Full.ExternalReferenceRun
import Spec.TypeScript.Full.NamespaceWordEval
import Spec.TypeScript.Full.EntityRun
import Spec.TypeScript.Full.NameEval

namespace Spec.TypeScript.Full

open Initial

def moduleNameReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  namespaceNameReply src ctx pos false (run grammar src d .identifier_reference ctx pos)

def moduleWordReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match run grammar src d .private_name ctx pos with
  | .fail .miss => moduleNameReply src ctx pos d
  | .fail reason => .fail reason
  | .hit n _ _ => .fail (.syntaxError n.span.stop)

def moduleRightReply (src : Source) (ctx : Context) (pos d : Nat) (x : Token) : Reply Node :=
  match moduleWordReply src ctx pos d with
  | .fail reason => .fail reason
  | .hit v stop tr =>
    if x.precedingLineBreak then
      match scan src stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if !next.precedingLineBreak && propertyWord next then .fail (.syntaxError x.span.start)
        else .hit v stop tr
    else .hit v stop tr

def moduleDot : Body .module_reference Node :=
  .tag ⟨"dot", by decide⟩ (.map (fun (_, _, n) => n)
    (.seq (tok .dot) (.seq (.negative (tok .less)) moduleRight)))

def moduleDotReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok dot =>
    if dot.kind = .dot then
      match scan src dot.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .less then .fail .miss
        else dotFinish .module_reference pos dot (moduleRightReply src ctx dot.span.stop d t)
    else .fail .miss

variable {src : Source} {ctx : Context} {pos d stop : Nat} {t : Token}
  {extra : Rule → Bool} {v : Node} {tr : Derivation}

theorem eval_moduleName :
    eval (owner := .module_reference) src (run (incremental extra) src d) ctx pos moduleIdentifier =
      moduleNameReply src ctx pos d := by
  have same : run (incremental extra) src d .identifier_reference =
      run grammar src d .identifier_reference := incremental_available (r := .identifier_reference) rfl
  rw [eval_moduleIdentifier, same, moduleNameReply]

private def moduleWord : Body .module_reference Node :=
  .choice (.validate (fun _ n => some n.span.stop) (.ref .private_name)) moduleIdentifier

private theorem eval_moduleWord :
    eval src (run (incremental extra) src d) ctx pos moduleWord =
      moduleWordReply src ctx pos d := by
  have same : run (incremental extra) src d .private_name =
      run grammar src d .private_name := incremental_available (r := .private_name) rfl
  rw [moduleWord, eval_choice, eval, eval_ref, same, eval_moduleName, moduleWordReply]
  cases run grammar src d .private_name ctx pos with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem eval_moduleRight (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src (run (incremental extra) src d) ctx pos moduleRight =
      moduleRightReply src ctx pos d t := by
  change eval src _ ctx pos (.map (fun ((_, n), _) => n) (.validate (fun _ ((x, _), next) =>
    if next.any (fun word => !word.precedingLineBreak && propertyWord word)
    then some x.span.start else none)
    (.suffix (fun _ (x, _) => x.precedingLineBreak)
      (.seq (.peek .normal) moduleWord) (.peek .normal)))) = _
  rw [eval, eval, eval, eval, eval, hs]
  simp only [eval_moduleWord, moduleRightReply]
  cases moduleWordReply src ctx pos d with
  | fail => rfl
  | hit v q tr =>
    cases h : t.precedingLineBreak with
    | false => simp [h, Derivation.append]
    | true =>
      cases hn : scan src q .normal ctx.mode with
      | error => simp [eval, h, hn]
      | ok next =>
        cases b : (!next.precedingLineBreak && propertyWord next) <;>
          simp [eval, h, hn, b, Derivation.append]

theorem eval_moduleDot :
    eval src (run (incremental extra) src d) ctx pos moduleDot =
      moduleDotReply src ctx pos d := by
  rw [moduleDot, eval_tag, ite_eq_left (by rfl), eval, eval, tok, eval, moduleDotReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok dot =>
    by_cases hd : dot.kind = .dot
    case neg => simp [hd, markReply]
    have hdot : dot.kind = .dot ∧ dot.kind ≠ .eof := ⟨hd, by rw [hd]; decide⟩
    simp only [ite_eq_left hdot, ite_eq_left hd]
    rw [eval, eval_negative, eval_importToken (by decide), importToken]
    cases ht : scan src dot.span.stop .normal ctx.mode with
    | error =>
      simp only [negativeReply, moduleRight, eval, ht]
      rfl
    | ok next =>
      by_cases hk : next.kind = .less
      case pos => simp [hk, negativeReply, markReply]
      simp only [ite_eq_right hk, negativeReply, eval_moduleRight ht]
      cases moduleRightReply src ctx dot.span.stop d next <;> rfl

theorem moduleWord_committed : moduleWordReply src ctx pos d ≠ .fail .miss := by
  rw [moduleWordReply]
  cases run grammar src d .private_name ctx pos with
  | hit => simp
  | fail why => cases why <;> first | exact namespaceName_committed false _ | simp

theorem moduleRight_committed (x : Token) :
    moduleRightReply src ctx pos d x ≠ .fail .miss := by
  rw [moduleRightReply]
  cases h : moduleWordReply src ctx pos d with
  | fail why => cases why <;> first | exact False.elim (moduleWord_committed h) | simp
  | hit v stop tr =>
    cases x.precedingLineBreak
    · simp
    simp only [↓reduceIte]
    cases scan src stop .normal ctx.mode with
    | error => simp
    | ok next => simp only; split <;> simp

theorem module_afterDot (miss : moduleDotReply src ctx pos d = .fail .miss)
    (hs : scan src pos .normal ctx.mode = .ok t) (hd : t.kind = .dot) :
    ∃ next, scan src t.span.stop .normal ctx.mode = .ok next ∧ next.kind = .less := by
  simp only [moduleDotReply, hs, ite_eq_left hd] at miss
  cases ht : scan src t.span.stop .normal ctx.mode with
  | error => simp [ht] at miss
  | ok next =>
    simp only [ht] at miss
    by_cases hk : next.kind = .less
    · exact ⟨_, rfl, hk⟩
    rw [ite_eq_right hk] at miss
    cases hm : moduleRightReply src ctx t.span.stop d next with
    | hit => rw [hm] at miss; contradiction
    | fail why =>
      rw [hm] at miss
      cases miss
      exact False.elim (moduleRight_committed next hm)

theorem moduleName_bounds (hit : moduleNameReply src ctx pos d = .hit v stop tr) :
    pos ≤ stop ∧ v.span.stop = stop ∧ stop ≤ src.length := by
  have named := namespaceName_hit hit
  cases d with
  | zero => contradiction
  | succ d =>
    rw [run_identifier_reference] at named
    cases hs : scan src pos .normal ctx.mode with
    | error => rw [hs] at named; contradiction
    | ok word =>
      have bounds := (scan_valid hs).1.1.bounds
      rw [hs, nameReply] at named
      split at named
      · cases named; exact ⟨bounds.1, rfl, bounds.2⟩
      · contradiction

private theorem moduleRight_bounds (hit : moduleRightReply src ctx pos d t = .hit v stop tr) :
    pos ≤ stop ∧ v.span.stop = stop ∧ stop ≤ src.length := by
  have word : moduleWordReply src ctx pos d = .hit v stop tr := by
    unfold moduleRightReply at hit
    split at hit
    · contradiction
    next n p seen h =>
      split at hit
      · split at hit
        · contradiction
        split at hit
        · contradiction
        cases hit; exact h
      · cases hit; exact h
  unfold moduleWordReply at word
  split at word <;> first | contradiction | exact moduleName_bounds word

theorem moduleDot_bounds (hit : moduleDotReply src ctx pos d = .hit v stop tr) :
    pos < stop ∧ v.span.stop = stop ∧ stop ≤ src.length := by
  unfold moduleDotReply at hit
  split at hit
  · contradiction
  next dot hs =>
    split at hit
    next hd =>
      have advance := scan_progress hs (by rw [hd]; decide)
      split at hit
      · contradiction
      next x _ =>
        split at hit
        · contradiction
        cases h : moduleRightReply src ctx dot.span.stop d x with
        | fail => rw [h] at hit; contradiction
        | hit n p trace =>
          have bounds := moduleRight_bounds h
          rw [h] at hit
          cases hit
          exact ⟨Nat.lt_of_lt_of_le advance.1 bounds.1, bounds.2⟩
    · contradiction

theorem moduleDot_progress (hit : moduleDotReply src ctx pos d = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  obtain ⟨lt, _, hi⟩ := moduleDot_bounds hit
  exact ⟨lt, hi⟩

theorem moduleDot_remaining {fuel : Nat} (bound : src.length - pos < fuel + 1)
    (hit : moduleDotReply src ctx pos d = .hit v stop tr) : src.length - stop < fuel := by
  obtain ⟨lt, le⟩ := moduleDot_progress hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

end Spec.TypeScript.Full
