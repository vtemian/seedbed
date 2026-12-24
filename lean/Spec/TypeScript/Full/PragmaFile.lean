import Spec.TypeScript.Full.Pragma
import Spec.TypeScript.Lexical.Leading

namespace Spec.TypeScript.Full

def pragmaPrefix (src : Source) (pos : Nat) : List Trivia :=
  match _h : Initial.triviaStep src pos with
  | .ok (some t) => t :: pragmaPrefix src t.span.stop
  | .ok none | .error _ => []
termination_by src.length - pos
decreasing_by
  obtain ⟨_, hl, hh⟩ := Initial.triviaStep_progress _h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

theorem pragmaPrefix_leading {src : Source} {pos stop : Nat} {items : List Trivia}
    (h : Initial.leading src pos = .ok (items, stop)) : pragmaPrefix src pos = items := by
  rw [Initial.leading] at h
  split at h
  · contradiction
  · rename_i he
    cases h
    rw [pragmaPrefix]
    split <;> grind
  · rename_i t he
    split at h
    · contradiction
    · rename_i tail last ht
      obtain ⟨_, hl, hh⟩ := Initial.triviaStep_progress he
      cases h
      have ih := pragmaPrefix_leading ht
      rw [pragmaPrefix]
      split <;> grind
termination_by src.length - pos
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

def filePragmas (src : Source) : List Pragma :=
  (pragmaPrefix src 0).filterMap (pragma src)

theorem filePragmas_mem {src : Source} {stop : Nat} {items : List Trivia} {p : Pragma}
    (h : Initial.leading src 0 = .ok (items, stop)) :
    p ∈ filePragmas src ↔ ∃ t ∈ items, t.kind = .lineComment ∧
        p.range = t.span ∧ pragma src t = some p := by
  rw [filePragmas, pragmaPrefix_leading h, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, ht, (pragma_origin hp).1, (pragma_origin hp).2.1, hp⟩
  · rintro ⟨t, ht, _, _, hp⟩
    exact ⟨t, ht, hp⟩

inductive PragmaIssue where
  | invalidReference (range : Span)
  | invalidMode (range : Span)
  | duplicateModule (range : Span)
  deriving DecidableEq, Repr

def Pragma.referenceIssue : Pragma → Option PragmaIssue
  | .reference range .invalid => some (.invalidReference range)
  | .reference _ (.types span .invalid _) => some (.invalidMode span)
  | _ => none

def moduleIssues : Bool → List Pragma → List PragmaIssue
  | _, [] => []
  | named, .amd range (.moduleName name) :: rest =>
    let tail := moduleIssues (name.start < name.stop) rest
    if named then .duplicateModule range :: tail else tail
  | named, _ :: rest => moduleIssues named rest

def pragmaIssues (ps : List Pragma) : List PragmaIssue :=
  (ps.map Pragma.name).eraseDups.flatMap fun name =>
    match name with
    | .reference => ps.filterMap Pragma.referenceIssue
    | .amdModule => moduleIssues false ps
    | .amdDependency => []

def withPragmaIssues {α : Type} (errors : List α) (ps : List Pragma) : List (Sum α PragmaIssue) :=
  errors.map Sum.inl ++ (pragmaIssues ps).map Sum.inr

theorem withPragmaIssues_first {α : Type} (errors : List α) (ps : List Pragma) :
    (withPragmaIssues errors ps).head? =
      (errors.head?.map Sum.inl <|> (pragmaIssues ps).head?.map Sum.inr) := by
  cases errors <;> simp [withPragmaIssues]

structure FileReference where
  value : Span
  preserve : Bool
  mode : ResolutionMode
  deriving DecidableEq, Repr

structure PragmaFields where
  files : List FileReference
  types : List FileReference
  libs : List FileReference
  moduleName : Option Span
  dependencies : List (Span × Option Span)
  deriving DecidableEq, Repr

def pragmaFields (ps : List Pragma) : PragmaFields :=
  { files := ps.filterMap fun
      | .reference _ (.path span keep) => some ⟨span, keep, .absent⟩
      | _ => none
    types := ps.filterMap fun
      | .reference _ (.types span mode keep) =>
        some ⟨span, keep, if mode == .invalid then .absent else mode⟩
      | _ => none
    libs := ps.filterMap fun
      | .reference _ (.lib span keep) => some ⟨span, keep, .absent⟩
      | _ => none
    moduleName := ps.reverse.findSome? fun
      | .amd _ (.moduleName span) => some span
      | _ => none
    dependencies := ps.filterMap fun
      | .amd _ (.dependency path name) => some (path, name)
      | _ => none }

end Spec.TypeScript.Full
