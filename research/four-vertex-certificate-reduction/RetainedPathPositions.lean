import FaceMeetsRetainedLabel
import CrossingPartners
import Mathlib.Data.List.Sort

namespace ThrackleEnumeration

noncomputable def retainedPositions {n m : ℕ} (w : Path30 n m) (i : Fin m) :
    List (Fin (m + 2)) := by
  classical
  exact (List.finRange (m + 2)).filter (fun u => decide (¬ PrivateLabel w (w i u)))

theorem mem_retainedPositions {n m : ℕ} (w : Path30 n m) (i : Fin m)
    (u : Fin (m + 2)) :
    u ∈ retainedPositions w i ↔ ¬ PrivateLabel w (w i u) := by
  classical
  simp [retainedPositions]

private theorem retained_sorted {n m : ℕ} (w : Path30 n m) (i : Fin m) :
    (retainedPositions w i).SortedLT := by
  classical
  exact List.sortedLT_iff_pairwise.mpr ((List.sortedLT_finRange _).pairwise.sublist List.filter_sublist)

theorem retained_internal_iff_shared {n m : ℕ}
    (w : Path30 n m) (i : Fin m) (u : Fin (m + 2))
    (internal : n ≤ (w i u).val) :
    u ∈ retainedPositions w i ↔ ∃ (j : Fin m) (v : Fin (m + 2)), i ≠ j ∧ w i u = w j v := by
  classical
  rw [mem_retainedPositions]
  constructor
  · intro retained
    by_contra! missing
    apply retained
    refine ⟨internal, ?_⟩
    intro j k v z first second
    have nowJ : i = j := Classical.byContradiction (fun different => missing j v different first.symm)
    have nowK : i = k := Classical.byContradiction (fun different => missing k z different second.symm)
    exact nowJ.symm.trans nowK
  · rintro ⟨j, v, distinct, shared⟩ privateLabel
    exact distinct (privateLabel.2 i j u v rfl shared.symm)

private theorem endpoint_positions {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) (i : Fin m) :
    0 ∈ retainedPositions w i ∧ Fin.last (m + 1) ∈ retainedPositions w i := by
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  rw [mem_retainedPositions, mem_retainedPositions]
  exact ⟨fun privateLabel => (Nat.not_lt_of_ge privateLabel.1) ((valid.2.1 i 0).2 (Or.inl rfl)),
    fun privateLabel => (Nat.not_lt_of_ge privateLabel.1)
      ((valid.2.1 i (Fin.last (m + 1))).2 (Or.inr rfl))⟩

private theorem internal_of_position {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (i : Fin m) (u : Fin (m + 2)) (notStart : u ≠ 0) (notEnd : u ≠ Fin.last (m + 1)) :
    n ≤ (w i u).val := by
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  exact Nat.le_of_not_gt (fun h => ((valid.2.1 i u).1 h).elim notStart notEnd)

private theorem positions_of_internal {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (i : Fin m) (u : Fin (m + 2)) (internal : n ≤ (w i u).val) :
    0 < u ∧ u < Fin.last (m + 1) := by
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have notStart : u ≠ 0 := fun h => (Nat.not_lt_of_ge internal) ((valid.2.1 i u).2 (Or.inl h))
  have notEnd : u ≠ Fin.last (m + 1) :=
    fun h => (Nat.not_lt_of_ge internal) ((valid.2.1 i u).2 (Or.inr h))
  refine ⟨?_, ?_⟩
  · by_contra! no
    exact notStart (Fin.ext (Nat.le_zero.mp no))
  · have upper : u.val ≤ m + 1 := Nat.le_of_lt_succ u.isLt
    exact lt_of_le_of_ne upper notEnd

/-- The retained positions of a row with no disjoint partner are its two endpoints in order. -/
theorem retained_no_partner {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (i : Fin m) (none : ∀ j, i ≠ j → ¬ EndpointsDisjoint w i j) :
    retainedPositions w i = [0, Fin.last (m + 1)] := by
  have ends := endpoint_positions valid i
  have orderedEndpoints : (0 : Fin (m + 2)) < Fin.last (m + 1) := by
    change 0 < m + 1
    omega
  have ordered : ([0, Fin.last (m + 1)] : List (Fin (m + 2))).SortedLT := by
    simp [List.sortedLT_iff_pairwise, orderedEndpoints]
  apply (retained_sorted w i).eq_of_mem_iff ordered
  intro u
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro member
    by_contra! middle
    have internal := internal_of_position valid i u middle.1 middle.2
    obtain ⟨j, v, distinct, shared⟩ := (retained_internal_iff_shared w i u internal).1 member
    exact none j distinct ((shareInternalLabel_iff_disjoint valid distinct).1 ⟨u, v, shared, internal⟩)
  · rintro (rfl | rfl)
    · exact ends.1
    · exact ends.2

/-- The compressed row of an edge with a disjoint partner contains their shared position. -/
theorem retained_of_partner {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    {i j : Fin m} (different : i ≠ j) (disjoint : EndpointsDisjoint w i j) :
    ∃ u v, w i u = w j v ∧ 4 ≤ (w i u).val ∧
      retainedPositions w i = [0, u, Fin.last (m + 1)] := by
  obtain ⟨u, v, shared, internal⟩ := (shareInternalLabel_iff_disjoint valid different).2 disjoint
  have ends := endpoint_positions valid i
  have middle := positions_of_internal valid i u internal
  have keepU := (retained_internal_iff_shared w i u internal).2 ⟨j, v, different, shared⟩
  have orderedEndpoints := middle.1.trans middle.2
  have ordered : ([0, u, Fin.last (m + 1)] : List (Fin (m + 2))).SortedLT := by
    simp [List.sortedLT_iff_pairwise, middle.1, middle.2, orderedEndpoints]
  refine ⟨u, v, shared, internal, (retained_sorted w i).eq_of_mem_iff ordered ?_⟩
  intro z
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro member
    by_cases atStart : z = 0
    · exact Or.inl atStart
    by_cases atEnd : z = Fin.last (m + 1)
    · exact Or.inr (Or.inr atEnd)
    have cz := internal_of_position valid i z atStart atEnd
    obtain ⟨k, a, other, same⟩ := (retained_internal_iff_shared w i z cz).1 member
    exact Or.inr (Or.inl (unique_shared_internal_position_four valid other different same shared cz internal))
  · rintro (rfl | rfl | rfl)
    · exact ends.1
    · exact keepU
    · exact ends.2

#print axioms retained_no_partner
#print axioms retained_of_partner

end ThrackleEnumeration
