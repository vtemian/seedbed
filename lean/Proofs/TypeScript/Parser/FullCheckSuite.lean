import Proofs.TypeScript.Check.FullEnum
import Proofs.TypeScript.Check.FullDialect
import Proofs.TypeScript.Check.FullAttributeResult
import Proofs.TypeScript.Parser.FullCheckEdges
import Proofs.TypeScript.Parser.FullCheckEvaluate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.checked

open Spec.TypeScript
open check_stack source_file

theorem enum_priority : ENUM_MEMBER_PRIVATE_NAME.val = 328 := by
  unfold ENUM_MEMBER_PRIVATE_NAME
  rfl

theorem duplicate_priority : JSX_REPEATED_NAME.val = 329 := by
  unfold JSX_REPEATED_NAME
  rfl

theorem empty_priority : JSX_EMPTY_ATTRIBUTE.val = 330 := by
  unfold JSX_EMPTY_ATTRIBUTE
  rfl

theorem comma_priority : JSX_COMMA_EXPRESSION.val = 331 := by
  unfold JSX_COMMA_EXPRESSION
  rfl

theorem assertion_priority : ANGLE_ASSERTION.val = 332 := by
  unfold ANGLE_ASSERTION
  rfl

theorem arrow_priority : ANGLE_ARROW.val = 333 := by
  unfold ANGLE_ARROW
  rfl

def ops (src : Slice U8) (x : SourceFile) : Operations :=
  ⟨check_view.next x, fun h _ progress => do
    let found ← check_view.header x h
    match found with
    | none => ok progress
    | some info =>
      let best ← evaluate src x h info progress.best
      ok { progress with best }⟩

def apply_check (p : Usize) (readSpan : Result (Option text.Span)) : Evaluator :=
  fun best => do
    let hit ← readSpan
    record best p hit

theorem apply_check_spec {env : Full.CheckEnv} {v : Full.Visit} {p : Usize}
    {c : Full.SyntaxCheck} {readSpan : Result (Option text.Span)}
    (index : Full.syntaxChecks[p.val]? = some c)
    (hit : readSpan ⦃ r => r.map specSpan = c.run env v ⦄) :
    Implements env v [(c, p.val)] (apply_check p readSpan) := by
  intro b a previous
  apply WP.spec_bind hit
  intro found result
  have step := record_spec (env := env) (v := v) (s := found) index result previous
  cases found with
  | none => cases b <;> exact step
  | some => exact step

variable {src : Slice U8} {x : SourceFile}

theorem record_slot {env : Full.CheckEnv} {v : Full.Visit} {p : Usize}
    {c : Full.SyntaxCheck} {s : Option text.Span}
    (index : Full.syntaxChecks[p.val]? = some c)
    (hit : s.map specSpan = c.run env v) :
    Implements env v [(c, p.val)] (fun best => record best p s) := by
  intro best answer prior
  simpa only [apply_check, Std.bind_ok] using apply_check_spec (env := env)
    (v := v) (readSpan := ok s) index ((WP.spec_ok _).mpr hit) prior

theorem jsx_spec (all : check_view.Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : check_view.At (specSource src) x h n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) (path : List Full.Ancestor) :
    Implements env ⟨n, path⟩ [(Full.DialectCheck.duplicate, 329), (Full.DialectCheck.empty, 330),
      (Full.DialectCheck.comma, 331)] (jsx src x h) := by
  intro b a previous
  rw [jsx]
  apply WP.spec_bind (check.dialect.check_jsx_check_using src all node env bytes path)
  intro reply hit
  have duplicate := @record_slot env ⟨n, path⟩ JSX_REPEATED_NAME Full.DialectCheck.duplicate _
    (by rw [duplicate_priority]; exact Full.DialectCheck.duplicate_index) hit.1
  have empty := @record_slot env ⟨n, path⟩ JSX_EMPTY_ATTRIBUTE Full.DialectCheck.empty _
    (by rw [empty_priority]; exact Full.DialectCheck.empty_index) hit.2.1
  have comma := @record_slot env ⟨n, path⟩ JSX_COMMA_EXPRESSION Full.DialectCheck.comma _
    (by rw [comma_priority]; exact Full.DialectCheck.comma_index) hit.2.2
  have verified := (duplicate.append (empty.append comma)) previous
  rw [duplicate_priority, empty_priority, comma_priority] at verified
  exact verified

theorem evaluate_spec (all : check_view.Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : check_view.At (specSource src) x h n)
    {info : check_view.Header} (hdr : check_view.HeaderRel info n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (path : List Full.Ancestor) :
    Implements env ⟨n, path⟩ (Full.rankedChecks Full.DialectCheck.active)
      (evaluate src x h info) := by
  have privateName := @apply_check_spec env ⟨n, path⟩ ENUM_MEMBER_PRIVATE_NAME Full.EnumCheck.entry _
    (by rw [enum_priority]; exact Full.EnumCheck.index)
    (check.check_enum_member_check_using all node)
  have attributes := @jsx_spec src x all h n node env bytes path
  have assertion := @apply_check_spec env ⟨n, path⟩ ANGLE_ASSERTION Full.DialectCheck.assertion _
    (by rw [assertion_priority]; exact Full.DialectCheck.assertion_index)
    (check.dialect.check_angle_check_using all node hdr env kind path .Assertion)
  have arrow := @apply_check_spec env ⟨n, path⟩ ANGLE_ARROW Full.DialectCheck.arrow _
    (by rw [arrow_priority]; exact Full.DialectCheck.arrow_index)
    (check.dialect.check_angle_check_using all node hdr env kind path .Arrow)
  intro b a previous
  have verified := (privateName.append (attributes.append (assertion.append arrow))) previous
  rw [enum_priority, assertion_priority, arrow_priority] at verified
  rw [Full.DialectCheck.ranked]
  simp only [apply_check, Std.bind_assoc] at verified
  rw [evaluate]
  exact verified

theorem sound (all : check_view.Complete (specSource src) x) (env : Full.CheckEnv)
    (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    Sound (ops src x) (check_view.projection (specSource src) x)
      (Full.visitBest (Full.rankedChecks Full.DialectCheck.active) env) (fun _ => True) := by
  refine Sound.independent ?_ Full.DialectCheck.independent ?_
  · intro h n c edges node suffix
    exact check_view.next_spec all node suffix
  · intro h n s fs b a node _ previous
    apply WP.spec_bind (all.header node)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (evaluate_spec all node hdr env bytes kind (Full.CheckCursor.path fs) previous)
    exact fun _ got => (WP.spec_ok _).mpr got

end seedbed_typescript.parser.full.checked
