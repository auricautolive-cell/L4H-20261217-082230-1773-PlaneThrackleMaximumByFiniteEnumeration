import FourVertexFaceMatch
import FourVertexPartnerExamples

namespace ThrackleEnumeration

private theorem rotationCounts_pos {m : ℕ} {edges : List ReducedFourVertex.Edge}
    (listed : edges ∈ ReducedFourVertex.endpointPairs.sublists.filter (fun es => es.length == m))
    (planar :
      let ds := ReducedFourVertex.darts edges
      let labels := (ds.toList.map ReducedFourVertex.Dart.vertex).eraseDups
      ∃ rows ∈ ReducedFourVertex.rotations ds labels,
        labels.length + ReducedFourVertex.faceCount ds rows = ds.size / 2 + 2) :
    0 < (ReducedFourVertex.rotationCounts m).2 := by
  let advance (totals : Nat × Nat) (es : List ReducedFourVertex.Edge) : Nat × Nat :=
    let ds := ReducedFourVertex.darts es
    let labels := (ds.toList.map ReducedFourVertex.Dart.vertex).eraseDups
    let systems := ReducedFourVertex.rotations ds labels
    let accepted := systems.filter
      (fun rows => labels.length + ReducedFourVertex.faceCount ds rows == ds.size / 2 + 2)
    (totals.1 + systems.length, totals.2 + accepted.length)
  have hit (totals : Nat × Nat) : 0 < (advance totals edges).2 := by
    let ds := ReducedFourVertex.darts edges
    let labels := (ds.toList.map ReducedFourVertex.Dart.vertex).eraseDups
    obtain ⟨rows, generated, euler⟩ := planar
    have accepted : rows ∈ (ReducedFourVertex.rotations ds labels).filter
        (fun rows => labels.length + ReducedFourVertex.faceCount ds rows == ds.size / 2 + 2) :=
      List.mem_filter.mpr ⟨generated, beq_iff_eq.mpr euler⟩
    exact Nat.lt_of_lt_of_le (List.length_pos_of_mem accepted) (Nat.le_add_left _ _)
  have monotone (gs : List (List ReducedFourVertex.Edge)) (totals : Nat × Nat) :
      totals.2 ≤ (gs.foldl advance totals).2 := by
    induction gs generalizing totals with
    | nil => exact le_rfl
    | cons es gs ih =>
      exact (Nat.le_add_right totals.2 _).trans (ih (advance totals es))
  have scan (gs : List (List ReducedFourVertex.Edge)) (totals : Nat × Nat)
      (present : edges ∈ gs) : 0 < (gs.foldl advance totals).2 := by
    induction gs generalizing totals with
    | nil => exact (List.not_mem_nil present).elim
    | cons es gs ih =>
      rcases List.mem_cons.mp present with rfl | later
      · exact (hit totals).trans_le (monotone gs (advance totals edges))
      · exact ih (advance totals es) later
  exact scan _ (0, 0) listed

/-- The frozen certificate test on four vertices accepts at most four edges. -/
theorem four_vertex_accepted_bound {m : ℕ} (accepted : accepts30 4 m = true) : m ≤ 4 := by
  simp only [accepts30, Bool.or_eq_true, decide_eq_true_eq] at accepted
  rcases accepted with rfl | ⟨w, r, valid⟩
  · decide
  obtain ⟨edges, index, listed, rowsMatch, reordered⟩ := four_certificate_graph_in_enumeration valid
  obtain ⟨sublist, length⟩ := List.mem_filter.mp listed
  have size : edges.length = m := beq_iff_eq.mp length
  have limit : m ≤ 6 := by
    rw [← size]
    exact (List.mem_sublists.mp sublist).length_le
  have positive := rotationCounts_pos listed
    (four_vertex_reduced_euler_match reordered edges size limit rowsMatch)
  by_contra! large
  have sizes : m = 5 ∨ m = 6 := by omega
  rcases sizes with rfl | rfl
  · rw [ReducedFourVertex.five_edge_reduced_rotation_count] at positive
    exact Nat.not_lt_zero _ positive
  · rw [ReducedFourVertex.six_edge_reduced_rotation_count] at positive
    exact Nat.not_lt_zero _ positive

/-- The maximum of the frozen finite certificate scan on four vertices is exactly four. -/
theorem enumeration_answer_four : answer30 4 = 4 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m included
    exact four_vertex_accepted_bound (Finset.mem_filter.mp included).2
  · apply Finset.le_sup (f := id)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), ?_⟩
    simp only [accepts30, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨_, _, four_vertex_rotation_certificate⟩

#print axioms enumeration_answer_four

end ThrackleEnumeration
