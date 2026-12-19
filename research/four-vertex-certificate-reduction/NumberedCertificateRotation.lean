import FourVertexDartNumbering
import RetainedCertificateRotation

namespace ThrackleEnumeration

open Equiv

/-- The original local rotation transferred to the enumerator's dart numbers. -/
noncomputable def numberedCertificateRotation {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i) :
    Perm (Fin (ReducedFourVertex.darts edges).size) :=
  (fourVertexDartNumbering valid edges length rowsMatch).permCongrHom (retainedRotation valid)

private theorem retained_number_corresponds {m : ℕ} {w : Path30 4 m} (d : RetainedDart w) :
    LabelCorresponds w (tail30 w d.val) (normalizedLabel w (tail30 w d.val)) :=
  normalizedLabel_corresponds d.val.1 (tailPosition d.val)
    ((mem_retainedPositions w _ _).2 d.property)

/-- Equality of the array's tail labels is exactly membership in one local rotation cycle. -/
theorem numberedCertificateRotation_cycle_iff {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m) (limit : m ≤ 6)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i)
    (a b : Fin (ReducedFourVertex.darts edges).size) :
    (numberedCertificateRotation valid edges length rowsMatch).SameCycle a b ↔
      (ReducedFourVertex.darts edges)[a.val].vertex = (ReducedFourVertex.darts edges)[b.val].vertex := by
  let numbers := fourVertexDartNumbering valid edges length rowsMatch
  obtain ⟨d, rfl⟩ := numbers.surjective a
  obtain ⟨e, rfl⟩ := numbers.surjective b
  let original := retainedRotation valid
  have transported : (numbers.permCongrHom original).SameCycle (numbers d) (numbers e) ↔
      original.SameCycle d e := by
    change (∃ k : ℤ, (numbers.permCongrHom original ^ k) (numbers d) = numbers e) ↔
      (∃ k : ℤ, (original ^ k) d = e)
    apply exists_congr
    intro k
    rw [← map_zpow]
    simp
  have atD := fourVertexDartNumbering_entry valid edges length rowsMatch d
  have atE := fourVertexDartNumbering_entry valid edges length rowsMatch e
  change (numbers.permCongrHom original).SameCycle (numbers d) (numbers e) ↔ _
  change (ReducedFourVertex.darts edges)[(numbers d).val] = _ at atD
  change (ReducedFourVertex.darts edges)[(numbers e).val] = _ at atE
  rw [atD, atE]
  refine transported.trans ((retainedRotation_cycle_iff valid d e).trans ?_)
  constructor
  · exact congrArg (normalizedLabel w)
  · intro equal
    change normalizedLabel w (tail30 w d.val) = normalizedLabel w (tail30 w e.val) at equal
    exact label_correspondence_injective valid limit (retained_number_corresponds d)
      (equal.symm ▸ retained_number_corresponds e)

/-- The numbered rotation still alternates the two original edges at each crossing. -/
theorem numberedCertificateRotation_alternates {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i)
    (a : Fin (ReducedFourVertex.darts edges).size)
    (internal : 4 ≤ (ReducedFourVertex.darts edges)[a.val].vertex) :
    (ReducedFourVertex.darts edges)[a.val].edge ≠
      (ReducedFourVertex.darts edges)[(numberedCertificateRotation valid edges length rowsMatch a).val].edge := by
  let numbers := fourVertexDartNumbering valid edges length rowsMatch
  obtain ⟨d, rfl⟩ := numbers.surjective a
  have atD := fourVertexDartNumbering_entry valid edges length rowsMatch d
  change (ReducedFourVertex.darts edges)[(numbers d).val] = _ at atD
  rw [atD] at internal
  have crossing := normalizedLabel_internal (retained_number_corresponds d) internal
  have atNext := fourVertexDartNumbering_entry valid edges length rowsMatch (retainedRotation valid d)
  change (ReducedFourVertex.darts edges)[(numbers (retainedRotation valid d)).val] = _ at atNext
  have next : numberedCertificateRotation valid edges length rowsMatch (numbers d) =
      numbers (retainedRotation valid d) := by
    change (numbers.permCongrHom (retainedRotation valid)) (numbers d) = _
    simp
  have sameDart := congrArg (fun i : Fin (ReducedFourVertex.darts edges).size =>
    (ReducedFourVertex.darts edges)[i.val]'i.isLt) next
  rw [atD, sameDart, atNext]
  intro same
  exact retainedRotation_alternates valid d crossing (Fin.ext same.symm)

#print axioms numberedCertificateRotation_cycle_iff
#print axioms numberedCertificateRotation_alternates

private def boundedNumber (size : ℕ) : Fin size ≃ {index : ℕ // index < size} where
  toFun index := ⟨index.val, index.isLt⟩
  invFun index := ⟨index.val, index.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def vertexDartNumbers (ds : Array ReducedFourVertex.Dart) (v : ℕ) : List ℕ :=
  (List.range ds.size).filter (fun i => ds[i]!.vertex == v)

theorem mem_vertexDartNumbers (ds : Array ReducedFourVertex.Dart) (v i : ℕ) :
    i ∈ vertexDartNumbers ds v ↔ i < ds.size ∧ ds[i]!.vertex = v := by
  simp [vertexDartNumbers]

/-- Extend the numbered permutation to natural numbers for the enumerator's indexing API. -/
noncomputable def numberedCertificateTurn {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i) :
    Perm ℕ :=
  (numberedCertificateRotation valid edges length rowsMatch).extendDomain
    (boundedNumber (ReducedFourVertex.darts edges).size)

theorem numberedCertificateTurn_apply {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i)
    (i : Fin (ReducedFourVertex.darts edges).size) :
    numberedCertificateTurn valid edges length rowsMatch i.val =
      (numberedCertificateRotation valid edges length rowsMatch i).val := by
  unfold numberedCertificateTurn
  exact Equiv.Perm.extendDomain_apply_image _ _ _

theorem numberedCertificateTurn_cycles {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m) (limit : m ≤ 6)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i)
    (vertex : ℕ) :
    (numberedCertificateTurn valid edges length rowsMatch).IsCycleOn
      ((vertexDartNumbers (ReducedFourVertex.darts edges) vertex).toFinset : Set ℕ) := by
  let ds := ReducedFourVertex.darts edges
  let rotation := numberedCertificateRotation valid edges length rowsMatch
  let current : Set (Fin ds.size) := {i | ds[i.val].vertex = vertex}
  have sameLabel (i j : Fin ds.size) :
      rotation.SameCycle i j ↔ ds[i.val].vertex = ds[j.val].vertex :=
    numberedCertificateRotation_cycle_iff valid edges length limit rowsMatch i j
  have preserves (i : Fin ds.size) : ds[(rotation i).val].vertex = ds[i.val].vertex :=
    ((sameLabel i (rotation i)).1 (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).symm
  have localCycle : rotation.IsCycleOn current := by
    refine ⟨⟨?_, rotation.injective.injOn, ?_⟩, ?_⟩
    · intro i h
      exact (preserves i).trans h
    · intro j h
      refine ⟨rotation.symm j, ?_, rotation.apply_symm_apply j⟩
      have same := preserves (rotation.symm j)
      have atJ := congrArg (fun i : Fin ds.size => ds[i.val]'i.isLt |>.vertex)
        (rotation.apply_symm_apply j)
      exact same.symm.trans (atJ.trans h)
    · intro i hi j hj
      exact (sameLabel i j).2 (hi.trans hj.symm)
  have extended := localCycle.extendDomain (boundedNumber ds.size)
  have identifies :
      (((↑) : {i : ℕ // i < ds.size} → ℕ) ∘ boundedNumber ds.size) '' current =
      ((vertexDartNumbers ds vertex).toFinset : Set ℕ) := by
    ext a
    change (∃ i : Fin ds.size, i ∈ current ∧ i.val = a) ↔ a ∈ (vertexDartNumbers ds vertex).toFinset
    rw [List.mem_toFinset, mem_vertexDartNumbers]
    constructor
    · rintro ⟨i, label, rfl⟩
      rw [getElem!_pos ds i.val i.isLt]
      exact ⟨i.isLt, label⟩
    · rintro ⟨bounded, label⟩
      rw [getElem!_pos ds a bounded] at label
      exact ⟨⟨a, bounded⟩, label, rfl⟩
  rw [identifies] at extended
  exact extended

#print axioms numberedCertificateTurn_cycles

end ThrackleEnumeration
