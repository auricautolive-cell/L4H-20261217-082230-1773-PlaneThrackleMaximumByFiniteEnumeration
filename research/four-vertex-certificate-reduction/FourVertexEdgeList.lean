import CrossingPartners
import EdgeReindexing
import ReducedFourVertex
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sublists

namespace ThrackleEnumeration

def endpointPair {m : ℕ} (w : Path30 4 m) (i : Fin m) : ReducedFourVertex.Edge :=
  ((w i 0).val, (w i (Fin.last (m + 1))).val)

private theorem pair_list_mem {m : ℕ} {w : Path30 4 m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) (i : Fin m) : endpointPair w i ∈ ReducedFourVertex.endpointPairs := by
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have startBelow := (valid.2.1 i 0).2 (Or.inl rfl)
  have endBelow := (valid.2.1 i (Fin.last (m + 1))).2 (Or.inr rfl)
  have ordered : (w i 0).val < (w i (Fin.last (m + 1))).val := valid.2.2.1 i
  simp only [endpointPair, ReducedFourVertex.endpointPairs, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  omega

private theorem endpointPair_injective {m : ℕ} {w : Path30 4 m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) : Function.Injective (endpointPair w) := by
  intro i j eq
  apply certificate_edges_injective valid
  exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

/-- An arbitrary four-vertex certificate can be reordered to an exact entry of the graph scan. -/
theorem four_certificate_graph_in_enumeration {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) :
    ∃ (edges : List ReducedFourVertex.Edge) (index : Fin m ≃ Fin m),
      edges ∈ ReducedFourVertex.endpointPairs.sublists.filter (fun edges => edges.length == m) ∧
      (∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w (index i)) ∧
      (let darts := index.prodCongr (Equiv.refl (Fin (m + 1) × Bool))
       valid30 (fun i => w (index i)) (fun d => darts.symm (r (darts d))) = true) := by
  let original := List.ofFn (endpointPair w)
  let edges := ReducedFourVertex.endpointPairs.filter (· ∈ original)
  have originalNodup : original.Nodup := List.nodup_ofFn.mpr (endpointPair_injective valid)
  have edgesNodup : edges.Nodup := List.Nodup.filter _ (by decide)
  have membership (p : ReducedFourVertex.Edge) : p ∈ edges ↔ p ∈ original := by
    simp only [edges, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact pair_list_mem valid i
  have size : edges.length = m := by
    have same : edges.Perm original :=
      (List.perm_ext_iff_of_nodup edgesNodup originalNodup).2 membership
    exact same.length_eq.trans List.length_ofFn
  have pick (i : Fin edges.length) : ∃ j : Fin m, endpointPair w j = edges.get i :=
    List.mem_ofFn.mp ((membership _).1 (List.get_mem edges i))
  choose chosen law using pick
  let index : Fin m → Fin m := fun i => chosen (Fin.cast size.symm i)
  have indexInjective : Function.Injective index := by
    intro i j eq
    have equal : edges.get (Fin.cast size.symm i) = edges.get (Fin.cast size.symm j) := by
      rw [← law, ← law]
      exact congrArg (endpointPair w) eq
    exact Fin.ext (congrArg (fun i : Fin edges.length => i.val) (edgesNodup.injective_get equal))
  let equiv : Fin m ≃ Fin m :=
    Equiv.ofBijective index ⟨indexInjective, Finite.surjective_of_injective indexInjective⟩
  refine ⟨edges, equiv, ?_, ?_, valid_reindex_edges w r equiv valid⟩
  · apply List.mem_filter.mpr
    exact ⟨List.mem_sublists.mpr List.filter_sublist, by simp [size]⟩
  · intro i h
    exact (law (Fin.cast size.symm i)).symm

#print axioms four_certificate_graph_in_enumeration

end ThrackleEnumeration
