import Spec.TypeScript.EvalTrace
import Spec.TypeScript.Full.ReadBounds
import Spec.TypeScript.Full.ReadImportClauseRun
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadProgress
import Spec.TypeScript.Full.ReadValidity

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d stop : Nat} {n : Node} {tr : Derivation}
  {v : Option Node × Option Node}

private def Begins (src : Input) (ctx : Context) (pos stop : Nat) : Prop :=
  ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
    t.span.stop ≤ stop ∧ stop ≤ src.length

private theorem tail_bounds {r : Rule} {α : Type} {a : Body r α} {x : α}
    (le : pos ≤ src.length)
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos a = .hit x stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  rcases src with ⟨bytes, _ | entry, lang⟩
  · change Doc.eval none bytes (Read.run grammar ⟨bytes, none, lang⟩ d) ctx pos a = _ at hit
    rw [run_plain, Doc.eval_plain] at hit
    exact (eval_safe (run_safe (JavaScript.grammar lang) bytes d) a ctx pos le _ _ _ hit).bounds
  · change Doc.eval (some entry) bytes (Read.run grammar ⟨bytes, some entry, lang⟩ d) ctx pos a = _ at hit
    rw [run_some] at hit
    have eq := Doc.eval_expand (Doc.run_expand (JavaScript.specialize lang grammar) bytes d (some entry))
      (some entry) ctx pos a
    rw [hit, Doc.expand] at eq
    exact (eval_safe (runFrom_safe (JavaScript.grammar lang) bytes d (some entry))
      (a.inJSDoc (some entry)) ctx pos le _ _ _ eq).bounds

private theorem after_token {r : Rule} {α : Type} {tail : Body r α} {k : TokenKind}
    {x : Token × α} (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos
      (.seq (tok k) tail) = .hit x stop tr) : Begins src ctx pos stop := by
  rw [Doc.eval, tok, Doc.eval] at hit
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rw [hs] at hit; cases hit
  | ok t =>
    rw [hs] at hit
    by_cases good : t.kind = k ∧ t.kind ≠ .eof
    case neg => simp only [ite_eq_right good] at hit; cases hit
    simp only [ite_eq_left good] at hit
    split at hit
    · contradiction
    next value q rest h =>
      have bound := (Read.scan_progress (src := src) (mode := ctx.mode)
        (pos := pos) (goal := .normal) (t := t) hs good.2).2
      cases hit
      exact ⟨t, hs, tail_bounds (src := src) bound h⟩

private theorem imports_first
    (hit : Read.run grammar src d .named_imports ctx pos = .hit n stop tr) :
    Begins src ctx pos stop := by
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos namedImports = _ at hit
    rw [namedImports, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext] at hit
    split at hit
    · contradiction
    next group q body h =>
      cases hit
      rw [specifierList, Form.delimited, Doc.eval] at h
      split at h
      · contradiction
      next parts next trace pair =>
        cases h
        exact after_token (src := src) pair

private theorem namespace_first
    (hit : Read.run grammar src d .namespace_import ctx pos = .hit n stop tr) :
    Begins src ctx pos stop := by
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos namespaceImport = _ at hit
    rw [namespaceImport, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext] at hit
    split at hit
    · contradiction
    next parts q first pair =>
      cases hit
      exact after_token (src := src) pair

private theorem bindings_first
    (hit : Read.run grammar src d .named_bindings ctx pos = .hit n stop tr) :
    Begins src ctx pos stop := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run_named_bindings] at hit
    cases hn : Read.run grammar src d .namespace_import ctx pos with
    | hit name q first =>
      rw [hn, markReply, choiceReply] at hit <;> try simp
      cases hit
      exact namespace_first hn
    | fail why =>
      cases why <;> rw [hn, markReply, choiceReply] at hit <;> try contradiction
      cases hi : Read.run grammar src d .named_imports ctx pos with
      | fail => rw [hi, markReply] at hit; contradiction
      | hit name q first =>
        rw [hi, markReply] at hit
        cases hit
        exact imports_first hi

private theorem import_tail_bounds {names : Option Node} (hp : pos ≤ src.length)
    (hit : importTailReply src ctx pos d = .hit names stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  unfold importTailReply at hit
  cases hc : namedCommaReply src ctx pos with
  | fail why =>
    cases why <;> rw [hc] at hit <;> try contradiction
    cases hit
    exact ⟨Nat.le_refl _, hp⟩
  | hit q next first =>
    rw [hc] at hit
    obtain ⟨same, lt, le⟩ := namedCommaReply_progress hc
    subst next
    cases hn : Read.run grammar src d .named_bindings ctx q with
    | fail why => cases why <;> simp [hn, cutReply] at hit
    | hit group last rest =>
      simp only [hn, cutReply] at hit
      cases hit
      have step := Read.run_progress grammar_checked (r := .named_bindings) rfl le hn
      exact ⟨Nat.le_of_lt (Nat.lt_trans lt step.1), step.2⟩

private theorem import_first
    (hit : importBindingsReply src ctx pos d = .hit v stop tr) :
    Begins src ctx pos stop := by
  unfold importBindingsReply at hit
  split at hit
  · split at hit
    · contradiction
    next names q trace hn => cases hit; exact bindings_first hn
  · contradiction
  next name next first h =>
    split at hit
    · contradiction
    next names last rest tail =>
      cases hit
      cases d with
      | zero => cases h
      | succ d =>
        rw [run_identifier_reference] at h
        cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
        | error => rw [hs] at h; cases h
        | ok t =>
          rw [hs, nameReply] at h
          split at h
          · cases h
            have hi := (Read.scan_valid (src := src) (mode := ctx.mode)
              (pos := pos) (goal := .normal) (t := t) hs).1.1.bounds.2
            exact ⟨t, hs, import_tail_bounds hi tail⟩
          · contradiction

theorem importBindingsReply_bounds {start : Nat}
    (left : start ≤ pos ∨ ∃ t,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ start = t.span.start)
    (hit : importBindingsReply src ctx pos d = .hit v stop tr) :
    start ≤ stop ∧ stop ≤ src.length := by
  obtain ⟨first, hs, front, last⟩ := import_first hit
  refine ⟨Nat.le_trans ?_ front, last⟩
  rcases left with le | ⟨t, ht, rfl⟩
  · have bounds := (Read.scan_valid (src := src) (mode := ctx.mode)
      (pos := pos) (goal := .normal) (t := first) hs).1.1.bounds
    exact Nat.le_trans le bounds.1
  · rw [hs] at ht
    cases ht
    exact (Doc.Reader.scanned_bounds hs).1

end Spec.TypeScript.Full.Read
