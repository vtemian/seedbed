import Proofs.CheckFutureDoc
import Proofs.CheckFutureName
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def aliasNameOf (nodes : List tree.Node) (id : tree.NodeId) : Option text.TextRange :=
  match nodes[id.val]? with
  | some ⟨.Alias a, _⟩ => some a.name
  | _ => none

theorem alias_name_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (id : tree.NodeId) :
    check.alias_name arena id ⦃ r => r = aliasNameOf arena.nodes.val id ⦄ := by
  unfold check.alias_name
  step with kind_at_eq h32 as ⟨o, ho⟩
  unfold aliasNameOf
  cases hn : arena.nodes.val[id.val]? with
  | none => simp [ho, hn]
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn, Option.map_some] at ho
    subst ho
    cases kind <;> simp

theorem aliasNameOf_inv {ns : List tree.Node} {id : tree.NodeId} {r : text.TextRange}
    (h : aliasNameOf ns id = some r) :
    ∃ nd al, ns[id.val]? = some nd ∧ nd.kind = .Alias al ∧ al.name = r := by
  unfold aliasNameOf at h
  cases hn : ns[id.val]? with
  | none => simp [hn] at h
  | some nd =>
    rcases nd with ⟨kind, range⟩
    simp only [hn] at h
    cases kind <;> simp at h
    subst h
    exact ⟨_, _, rfl, rfl, rfl⟩

theorem aliasNameOf_of {ns : List tree.Node} {id : tree.NodeId} {nd : tree.Node} {al : tree.Alias}
    (hn : ns[id.val]? = some nd) (hk : nd.kind = .Alias al) :
    aliasNameOf ns id = some al.name := by
  rcases nd with ⟨kind, range⟩
  simp only at hk
  subst hk
  simp [aliasNameOf, hn]

theorem check_alias_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (id : tree.NodeId) (k : Nat) (n : Spec.Node)
    (hm : meaning (treeView arena) k id = some n) :
    check.check_alias source arena id ⦃ r =>
      CheckResult (Spec.Check.aliasBad (specSrc source) n = true) r ⦄ := by
  obtain ⟨k', rfl⟩ := meaning_pos hm
  unfold check.check_alias
  step with alias_name_eq h32 as ⟨o, ho⟩
  cases hno : aliasNameOf arena.nodes.val id with
  | none =>
    rw [hno] at ho
    subst ho
    simp only [WP.spec_ok]
    apply CheckResult.ok
    have : ∀ t a sp, n ≠ .importAlias t a sp := by
      intro t a sp h
      subst h
      obtain ⟨nd, al, hn, hk, -⟩ := meaning_alias hm
      rw [aliasNameOf_of (ns := arena.nodes.val) hn hk] at hno
      cases hno
    cases n <;> first | exact absurd rfl (this _ _ _) | simp [Spec.Check.aliasBad]
  | some nm =>
    rw [hno] at ho
    subst ho
    obtain ⟨nd, al, hn, hk, rfl⟩ := aliasNameOf_inv hno
    obtain ⟨a, sp, rfl⟩ := forward_alias (v := treeView arena) hn hk hm
    step with feature_name_ok_eq as ⟨b, hb⟩
    split
    next hbt =>
      simp only [WP.spec_ok]
      apply CheckResult.ok
      have : Spec.Check.featureNameOk (specSrc source) (specSpan al.name) = true := by
        rw [← hb]; exact hbt
      simp [Spec.Check.aliasBad, this]
    next hbf =>
      step with refuse_eq as ⟨pe, hpe⟩
      apply CheckResult.err
      · have : Spec.Check.featureNameOk (specSrc source) (specSpan al.name) = false := by
          rw [← hb]; simpa using hbf
        simp [Spec.Check.aliasBad, this]
      · exact ⟨_, hpe⟩

theorem mapM_some_get {α β : Type} {f : α → Option β} {ids : List α} {As : List β}
    (h : ids.mapM f = some As) :
    As.length = ids.length ∧ ∀ i (hi : i < ids.length), f ids[i] = As[i]? := by
  induction ids generalizing As with
  | nil =>
    simp at h
    subst h
    simp
  | cons a l ih =>
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hr : List.mapM f l with
      | none => simp [hf, hr] at h
      | some rest =>
        simp [hf, hr] at h
        subst h
        obtain ⟨hl, hg⟩ := ih hr
        refine ⟨by simp [hl], ?_⟩
        intro i hi
        cases i with
        | zero => simpa using hf
        | succ j => simpa using hg j (by simpa using hi)

end seedbed_python.checkpass
