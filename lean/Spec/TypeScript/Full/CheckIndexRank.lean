import Spec.TypeScript.Full.CheckDialectRank
import Spec.TypeScript.Full.CheckIndexRun

namespace Spec.TypeScript.Full.IndexCheck

private def following : List SyntaxCheck :=
  typeOperatorChecks ++ placementChecks ++ ambientChecks ++ ambientModuleChecks ++
    namespaceChecks ++ importClauseChecks ++ importArgumentChecks ++ attributeChecks ++
    regexChecks ++ variableChecks ++ localChecks ++ dialectChecks ++
    dynamicNameChecks ++ formChecks

theorem suffix : syntaxChecks.drop 200 = indexChecks ++ following := by
  have tail : indexChecks ++ following <:+ syntaxChecks := by
    simp only [syntaxChecks, following, List.append_assoc]
    repeat' first | exact ⟨[], rfl⟩ | apply List.suffix_append_of_suffix
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have base : 352 - (indexChecks ++ following).length = 200 := by decide +kernel
  rw [base] at tail
  exact tail.symm

def ranks := indexChecks.zipIdx 200

def active : CheckMask
  | .index_check, _ => true
  | r, k => DialectCheck.active r k

private theorem indexed (k : Nat) :
    indexedCheck (200 + k) = (indexChecks ++ following)[k]?.map fun c => (c, 200 + k) := by
  rw [indexedCheck, ← List.getElem?_drop, suffix]

theorem ranked : rankedChecks active = ranks ++ rankedChecks DialectCheck.active := by
  have positions : (rankedChecks active).map Prod.snd =
      [200 + 0, 200 + 1, 200 + 2, 200 + 3, 200 + 4, 200 + 5, 200 + 6, 200 + 7, 200 + 8] ++
        (rankedChecks DialectCheck.active).map Prod.snd := by decide +kernel
  rw [ranked_at active positions, List.filterMap_append, ← ranked_at DialectCheck.active rfl]
  simp only [List.filterMap_cons, List.filterMap_nil, indexed]
  rfl

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ranked]
  intro p mem
  rcases List.mem_append.mp mem with left | right
  · simp only [ranks, indexChecks, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons,
      List.not_mem_nil, or_false] at left
    rcases left with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro env v i <;> rfl
  · exact DialectCheck.independent p right

def Fault.priority : Fault → Nat
  | .modifier => 200
  | .arity => 201
  | .rest => 203
  | .parameterModifier => 204
  | .optional => 205
  | .initializer => 206
  | .untyped => 207
  | .result => 208

def Fault.issue (k : Fault) (s : Span) : SyntaxIssue :=
  ⟨.index_check, k.key, s, k.priority⟩

def commaIssue (s : Span) : SyntaxIssue :=
  ⟨.index_check, ⟨"trailing_comma", by decide⟩, s, 202⟩

theorem priority_key (k : Fault) :
    checkAlternatives[k.priority]? = some (.index_check, k.key.val) := by
  cases k <;> decide +kernel

theorem comma_key : checkAlternatives[202]? = some (.index_check, "trailing_comma") := by
  decide +kernel

def Report.pair (d : Report) : Best × Best :=
  let mark := d.comma.map commaIssue
  match d.problem with
  | none => (mark, none)
  | some (k, s) =>
    let hit := some (k.issue s)
    if k.priority < 202 then (hit, mark) else (mark, hit)

theorem ordered (env : CheckEnv) (v : Visit) :
    ranks.filterMap (SyntaxCheck.issue env v) =
      (result v).pair.1.toList ++ (result v).pair.2.toList := by
  simp only [ranks, indexChecks, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons,
    List.filterMap_nil, SyntaxCheck.issue, SyntaxCheck.fromChoice, ← issue_eq, ← comma_eq]
  generalize result v = d
  rcases d with ⟨_ | ⟨_ | _ | _ | _ | _ | _ | _ | _, s⟩, _ | c⟩ <;> rfl

end Spec.TypeScript.Full.IndexCheck
