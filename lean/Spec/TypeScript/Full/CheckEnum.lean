import Spec.TypeScript.Full.CheckRankedVisit
import Spec.TypeScript.Full.CheckRegistry
import Spec.TypeScript.Full.CheckSlots

namespace Spec.TypeScript.Full

theorem ranked_singleton (active : CheckMask) {p : Nat} {c : SyntaxCheck}
    (index : syntaxChecks[p]? = some c)
    (positions : (rankedChecks active).map Prod.snd = [p]) :
    rankedChecks active = [(c, p)] := by
  obtain ⟨⟨entry, i⟩, eq, hi⟩ := List.map_eq_singleton_iff.mp positions
  change i = p at hi
  subst i
  have mem : (entry, p) ∈ rankedChecks active := by rw [eq]; exact List.Mem.head _
  unfold rankedChecks at mem
  have same := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp mem).1
  rw [index] at same
  rw [eq, Option.some.inj same]

namespace EnumCheck

def active : CheckMask
  | .enum_member_check, name => name == "private_name"
  | _, _ => false

def entry := SyntaxCheck.localCheck (r := .enum_member_check) rfl
  (enumMemberChecks.get ⟨0, by decide⟩)

theorem index : syntaxChecks[328]? = some entry := by
  have tail : [entry] ++ dialectChecks ++ dynamicNameChecks ++ formChecks <:+ syntaxChecks := by
    unfold syntaxChecks
    apply List.suffix_append_self_iff.mpr
    apply List.suffix_append_self_iff.mpr
    apply List.suffix_append_self_iff.mpr
    apply List.suffix_append_of_suffix
    exact ⟨jsdocChecks.map (SyntaxCheck.localCheck (r := .jsdoc_type_check) rfl), rfl⟩
  rw [List.suffix_iff_eq_drop, checkAlternatives_size] at tail
  have pos : 352 - ([entry] ++ dialectChecks ++ dynamicNameChecks ++ formChecks).length = 328 :=
    rfl
  rw [pos] at tail
  rw [← List.head?_drop, ← tail]
  rfl

theorem ranked : rankedChecks active = [(entry, 328)] :=
  ranked_singleton active index (by decide +kernel)

theorem independent : IgnoresRegex (rankedChecks active) := by
  rw [ranked]
  intro p mem
  obtain rfl := List.mem_singleton.mp mem
  intro env v issue
  rfl

theorem run (env : CheckEnv) (v : Visit) : entry.run env v = v.node.privateEnumName := rfl

theorem off {n : Node} (ne : n.kind ≠ .enumMember) : n.privateEnumName = none := by
  unfold Node.privateEnumName
  split
  · exact False.elim (ne rfl)
  · rfl

theorem member {n : Node} (eq : n.kind = .enumMember) :
    ∃ key, (CheckView.fields n)[0]? = some ⟨"name", .one (some key)⟩ ∧
      n.atRole "name" = some key ∧
      n.privateEnumName = if key.kind == .privateIdentifier then some key.span else none := by
  obtain ⟨span, kind, body, flags⟩ := n
  change kind = .enumMember at eq
  subst kind
  cases body with
  | child key rest =>
    cases rest with
    | optional value tail =>
      cases tail
      exact ⟨key, rfl, rfl, rfl⟩

end EnumCheck

end Spec.TypeScript.Full
