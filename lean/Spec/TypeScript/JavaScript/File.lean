import Spec.TypeScript.EvalTrace
import Spec.TypeScript.Full.FileSourceRun
import Spec.TypeScript.JavaScript.Grammar

namespace Spec.TypeScript.JavaScript

abbrev File := Initial.Items Full.Node × Token

def tree (src : Source) (f : File) : Full.Node :=
  Full.sourceRoot ⟨0, src.length⟩ false {} f.1 f.2.span

theorem tree_children (src : Source) (f : File) :
    (tree src f).children = f.1.values ++ [.mk f.2.span .endOfFileToken .nil {}] := rfl

def context (kind : FileKind) (goal : SourceType) : Initial.Context :=
  ⟨kind.scannerMode, { awaitContext := goal == .module }⟩

def parse (src : Source) (kind : FileKind) (defaultType : SourceType) (depth : Nat) :
    Initial.Reply File :=
  match validateUtf8 src 0 with
  | some d => .fail (.lexical d)
  | none =>
    let goal := kind.sourceType defaultType
    Initial.runFile (grammar (.javascript goal)) src (context kind goal) depth

def parseFile (src : Source) (kind : FileKind) (defaultType : SourceType) : Initial.Reply File :=
  parse src kind defaultType (Full.ranks.fuel src)

theorem context_await (kind : FileKind) (defaultType : SourceType) :
    (context kind (kind.sourceType defaultType)).flags.awaitContext = true ↔
      kind = .mjs ∨ (kind = .js ∨ kind = .jsx) ∧ defaultType = .module := by
  simp only [context, beq_iff_eq, FileKind.module_iff]

theorem mjs (src : Source) (defaultType : SourceType) (depth : Nat) :
    parse src .mjs defaultType depth = parse src .js .module depth := rfl

theorem cjs (src : Source) (defaultType : SourceType) (depth : Nat) :
    parse src .cjs defaultType depth = parse src .js .script depth := rfl

variable {src : Source} {kind : FileKind} {defaultType : SourceType} {depth : Nat}

theorem parse_replay {f : File} {stop : Nat} {tr : Initial.Derivation}
    (hit : parse src kind defaultType depth = .hit f stop tr) :
    validateUtf8 src 0 = none ∧ stop = src.length ∧ f.2.kind = .eof ∧
      Initial.replay src 0 (tr.tokens.map Token.goal) kind.scannerMode = some tr.tokens ∧
      TypeScript.rebuild src tr.tokens = src := by
  rw [parse] at hit
  split at hit
  · contradiction
  next valid =>
    obtain ⟨endPos, last, replay⟩ := Initial.runFile_replay hit
    exact ⟨valid, endPos, last, replay, Initial.runFile_rebuild hit⟩

def Finished : Initial.Reply File → Prop
  | .hit .. | .fail (.lexical _) | .fail (.syntaxError _) => True
  | .fail _ => False

theorem fuel_enough (src : Source) (kind : FileKind) (defaultType : SourceType) (depth : Nat)
    (hd : Full.ranks.fuel src ≤ depth) : Finished (parse src kind defaultType depth) := by
  let goal := kind.sourceType defaultType
  have hw := Nat.lt_of_lt_of_le (Full.ranks.enough src 0 .file) hd
  have ok := Initial.Ranks.run_settled (ctx := context kind goal)
    (grammar_checked (.javascript goal)) (by rfl) (Nat.zero_le _) hw
  rw [parse]
  split
  · trivial
  rw [Initial.runFile]
  cases h : Initial.run (grammar (.javascript goal)) src depth .file (context kind goal) 0 with
  | fail why =>
    rw [h] at ok
    cases why <;> exact ok
  | hit items next tr =>
    simp only
    split
    · trivial
    · split <;> trivial

theorem parse_outcome (src : Source) (kind : FileKind) (defaultType : SourceType) (depth : Nat) :
    parse src kind defaultType depth = .fail .exhausted ∨
      parse src kind defaultType depth = parseFile src kind defaultType := by
  rw [parseFile, parse, parse]
  cases validateUtf8 src 0 with
  | some => exact .inr rfl
  | none =>
    let goal := kind.sourceType defaultType
    rcases Initial.Ranks.run_outcome (src := src) (r := .file) (ctx := context kind goal)
      (grammar_checked (.javascript goal)) (by rfl) (Nat.zero_le _) depth with he | same
    · left
      rw [Initial.runFile, he]
    · right
      rw [Initial.runFile, Initial.runFile, same]

end Spec.TypeScript.JavaScript
