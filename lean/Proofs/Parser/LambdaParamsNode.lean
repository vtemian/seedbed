import Proofs.Parser.LambdaHitty
import Proofs.Parser.LambdaArgs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem MeansO.mapM {l : View} {o : Option tree.NodeId} {n : Option Spec.Node} (h : MeansO l o n) :
    ∃ K, ∀ K', K ≤ K' → o.mapM (meaning l K') = some n := by
  cases o with
  | none =>
    cases n with
    | none => exact ⟨0, fun _ _ => rfl⟩
    | some n => exact absurd h (by simp [MeansO])
  | some i =>
    cases n with
    | none => exact absurd h (by simp [MeansO])
    | some n =>
      obtain ⟨k, hk⟩ := h
      refine ⟨k, fun K' hK' => ?_⟩
      have e1 := meaning_le_gen (View.Sub.refl l) k K' hK' _ _ hk
      simp [Option.mapM, e1]

theorem arguments_means (l : View) (id : tree.NodeId) (pl al kl dl : tree.NodeList)
    (kdl : tree.OptionalNodeList) (va kw : Option tree.NodeId) (range : text.TextRange)
    (pos ars kos dfs : List tree.NodeId) (kds : List (Option tree.NodeId))
    (poN arN koN dfN : List Spec.Node) (kdN : List (Option Spec.Node)) (vaN kwN : Option Spec.Node)
    (hid : id.val = l.nodes.length)
    (hpo : slice l.lists pl.start.val pl.len.val = some pos)
    (har : slice l.lists al.start.val al.len.val = some ars)
    (hko : slice l.lists kl.start.val kl.len.val = some kos)
    (hdf : slice l.lists dl.start.val dl.len.val = some dfs)
    (hkd : slice l.olists kdl.start.val kdl.len.val = some kds)
    (mpo : MeansAll l pos poN) (mar : MeansAll l ars arN) (mko : MeansAll l kos koN)
    (mdf : MeansAll l dfs dfN) (mkd : MeansOAll l kds kdN) (mva : MeansO l va vaN)
    (mkw : MeansO l kw kwN) :
    Means (l.push ⟨.Arguments ⟨pl, al, va, kl, kdl, kw, dl⟩, range⟩) id
      (.arguments poN arN vaN koN kdN kwN dfN (specSpan range)) := by
  obtain ⟨K1, h1⟩ := mpo
  obtain ⟨K2, h2⟩ := mar
  obtain ⟨K3, h3⟩ := mko
  obtain ⟨K4, h4⟩ := mdf
  obtain ⟨K5, h5⟩ := mkd
  obtain ⟨K6, h6⟩ := mva.mapM
  obtain ⟨K7, h7⟩ := mkw.mapM
  let K := max (max (max (max (max (max K1 K2) K3) K4) K5) K6) K7
  have hs := View.Sub.push l ⟨.Arguments ⟨pl, al, va, kl, kdl, kw, dl⟩, range⟩
  have l1 : K1 ≤ K := by simp only [K]; scalar_tac
  have l2 : K2 ≤ K := by simp only [K]; scalar_tac
  have l3 : K3 ≤ K := by simp only [K]; scalar_tac
  have l4 : K4 ≤ K := by simp only [K]; scalar_tac
  have l5 : K5 ≤ K := by simp only [K]; scalar_tac
  have l6 : K6 ≤ K := by simp only [K]; scalar_tac
  have l7 : K7 ≤ K := by simp only [K]; scalar_tac
  have e1 := listMapM_le (fun x => meaning_le hs K x) pos poN (h1 K l1)
  have e2 := listMapM_le (fun x => meaning_le hs K x) ars arN (h2 K l2)
  have e3 := listMapM_le (fun x => meaning_le hs K x) kos koN (h3 K l3)
  have e4 := listMapM_le (fun x => meaning_le hs K x) dfs dfN (h4 K l4)
  have e5 := listMapM_le (fun o => optionMapM_le (fun x => meaning_le hs K x) o) kds kdN (h5 K l5)
  have e6 := optionMapM_le (fun x => meaning_le hs K x) va vaN (h6 K l6)
  have e7 := optionMapM_le (fun x => meaning_le hs K x) kw kwN (h7 K l7)
  simp only [View.push] at e1 e2 e3 e4 e5 e6 e7
  refine ⟨K + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hpo, har, hko, hdf, hkd, Option.bind_some, e1, e2, e3, e4, e5, e6, e7]
  rfl

end seedbed_python.parser
