import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadNamespaceWordEval
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ExternalReferenceRun
import Spec.TypeScript.Full.NamespaceWordEval
import Spec.TypeScript.Full.EntityRun
import Spec.TypeScript.Full.NameEval

namespace Spec.TypeScript.Full

open Initial

def moduleNameReply (src : Read.Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  Read.namespaceNameReply src ctx pos false (Read.run grammar src d .identifier_reference ctx pos)

def moduleWordReply (src : Read.Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Read.run grammar src d .private_name ctx pos with
  | .fail .miss => moduleNameReply src ctx pos d
  | .fail reason => .fail reason
  | .hit n _ _ => .fail (.syntaxError n.span.stop)

def moduleRightReply (src : Read.Input) (ctx : Context) (pos d : Nat) (x : Token) : Reply Node :=
  match moduleWordReply src ctx pos d with
  | .fail reason => .fail reason
  | .hit v stop tr =>
    if x.precedingLineBreak then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
      | .error e => .fail (.lexical e)
      | .ok next =>
        if !next.precedingLineBreak && propertyWord next then .fail (.syntaxError x.span.start)
        else .hit v stop tr
    else .hit v stop tr

def moduleDot : Body .module_reference Node :=
  .tag ⟨"dot", by decide⟩ (.map (fun (_, _, n) => n)
    (.seq (tok .dot) (.seq (.negative (tok .less)) moduleRight)))

def moduleDotReply (src : Read.Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok dot =>
    if dot.kind = .dot then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .less then .fail .miss
        else dotFinish .module_reference pos dot (moduleRightReply src ctx dot.span.stop d t)
    else .fail .miss

variable {src : Read.Input} {ctx : Context} {pos d stop : Nat} {t : Token}
  {extra : Rule → Bool} {v : Node} {tr : Derivation}

theorem eval_moduleName :
    Doc.eval (owner := .module_reference) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos moduleIdentifier =
      moduleNameReply src ctx pos d := by
  have same : Read.run (incremental extra) src d .identifier_reference =
      Read.run grammar src d .identifier_reference := Read.incremental_available (r := .identifier_reference) rfl
  rw [Read.eval_moduleIdentifier (src := src), same, moduleNameReply]

private def moduleWord : Body .module_reference Node :=
  .choice (.validate (fun _ n => some n.span.stop) (.ref .private_name)) moduleIdentifier

private theorem eval_moduleWord :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos moduleWord =
      moduleWordReply src ctx pos d := by
  have same : Read.run (incremental extra) src d .private_name =
      Read.run grammar src d .private_name := Read.incremental_available (r := .private_name) rfl
  rw [moduleWord, Doc.eval_choice, Doc.eval, Doc.eval_ref, same, eval_moduleName (src := src), moduleWordReply]
  cases Read.run grammar src d .private_name ctx pos with
  | fail why => cases why <;> rfl
  | hit => rfl

theorem eval_moduleRight (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos moduleRight =
      moduleRightReply src ctx pos d t := by
  change Doc.eval src.entry src.bytes _ ctx pos (.map (fun ((_, n), _) => n) (.validate (fun _ ((x, _), next) =>
    if next.any (fun word => !word.precedingLineBreak && propertyWord word)
    then some x.span.start else none)
    (.suffix (fun _ (x, _) => x.precedingLineBreak)
      (.seq (.peek .normal) moduleWord) (.peek .normal)))) = _
  rw [Doc.eval, Doc.eval, Doc.eval, Doc.eval, Doc.eval, hs]
  simp only [eval_moduleWord (src := src), moduleRightReply]
  cases moduleWordReply src ctx pos d with
  | fail => rfl
  | hit v q tr =>
    cases h : t.precedingLineBreak with
    | false => simp [h, Derivation.append]
    | true =>
      cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
      | error => simp [Doc.eval, h, hn]
      | ok next =>
        cases b : (!next.precedingLineBreak && propertyWord next) <;>
          simp [Doc.eval, h, hn, b, Derivation.append]

theorem eval_moduleDot :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos moduleDot =
      moduleDotReply src ctx pos d := by
  rw [moduleDot, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, tok, Doc.eval, moduleDotReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok dot =>
    by_cases hd : dot.kind = .dot
    case neg => simp [hd, markReply]
    have hdot : dot.kind = .dot ∧ dot.kind ≠ .eof := ⟨hd, by rw [hd]; decide⟩
    simp only [ite_eq_left hdot, ite_eq_left hd]
    rw [Doc.eval, Doc.eval_negative, eval_importToken (src := src) (by decide), importToken]
    cases ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal with
    | error =>
      simp only [negativeReply, moduleRight, Doc.eval, ht]
      rfl
    | ok next =>
      by_cases hk : next.kind = .less
      case pos => simp [hk, negativeReply, markReply]
      simp only [ite_eq_right hk, negativeReply, eval_moduleRight (src := src) ht]
      cases moduleRightReply src ctx dot.span.stop d next <;> rfl

theorem moduleWord_committed : moduleWordReply src ctx pos d ≠ .fail .miss := by
  rw [moduleWordReply]
  cases Read.run grammar src d .private_name ctx pos with
  | hit => simp
  | fail why => cases why <;> first | exact Read.namespaceName_committed false _ | simp

theorem moduleRight_committed (x : Token) :
    moduleRightReply src ctx pos d x ≠ .fail .miss := by
  rw [moduleRightReply]
  cases h : moduleWordReply src ctx pos d with
  | fail why => cases why <;> first | exact False.elim (moduleWord_committed h) | simp
  | hit v stop tr =>
    cases x.precedingLineBreak
    · simp
    simp only [↓reduceIte]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
    | error => simp
    | ok next => simp only; split <;> simp

theorem module_afterDot (miss : moduleDotReply src ctx pos d = .fail .miss)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (hd : t.kind = .dot) :
    ∃ next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal = .ok next ∧ next.kind = .less := by
  simp only [moduleDotReply, hs, ite_eq_left hd] at miss
  cases ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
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
    pos ≤ stop ∧ v.span.stop = stop ∧ stop ≤ src.bytes.length := by
  have named := Read.namespaceName_hit hit
  cases d with
  | zero => contradiction
  | succ d =>
    rw [Read.run_identifier_reference] at named
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rw [hs] at named; contradiction
    | ok word =>
      have bounds := (Read.scan_valid (src := src) hs).1.1.bounds
      rw [hs, nameReply] at named
      split at named
      · cases named; exact ⟨bounds.1, rfl, bounds.2⟩
      · contradiction

private theorem moduleRight_bounds (hit : moduleRightReply src ctx pos d t = .hit v stop tr) :
    pos ≤ stop ∧ v.span.stop = stop ∧ stop ≤ src.bytes.length := by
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
    pos < stop ∧ v.span.stop = stop ∧ stop ≤ src.bytes.length := by
  unfold moduleDotReply at hit
  split at hit
  · contradiction
  next dot hs =>
    split at hit
    next hd =>
      have advance := Read.scan_progress (src := src) hs (by rw [hd]; decide)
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
    pos < stop ∧ stop ≤ src.bytes.length := by
  obtain ⟨lt, _, hi⟩ := moduleDot_bounds hit
  exact ⟨lt, hi⟩

theorem moduleDot_remaining {fuel : Nat} (bound : src.bytes.length - pos < fuel + 1)
    (hit : moduleDotReply src ctx pos d = .hit v stop tr) : src.bytes.length - stop < fuel := by
  obtain ⟨lt, le⟩ := moduleDot_progress hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

end Spec.TypeScript.Full
