import ReducedFourVertex
import CycleOrder
import Mathlib.Data.List.Zip

namespace ThrackleEnumeration

/-- The vertex scan contains the darts of any single rotation cycle on the incident indices
when consecutive darts at an internal label belong to different original edges. -/
theorem reduced_vertex_cycle_contains
    (ds : Array ReducedFourVertex.Dart) (vertex : ℕ) (turn : Equiv.Perm ℕ)
    (first : ℕ) (rest : List ℕ)
    (incident : (List.range ds.size).filter (fun i => ds[i]!.vertex == vertex) = first :: rest)
    (cycle : turn.IsCycleOn ((first :: rest).toFinset : Set ℕ))
    (alternates : ∀ i ∈ first :: rest, 4 ≤ vertex → ds[i]!.edge ≠ ds[turn i]!.edge) :
    ∃ part ∈ ReducedFourVertex.vertexCycles ds vertex,
      (part.map Prod.fst).Perm (first :: rest) ∧
      ∀ pair ∈ part, turn pair.1 = pair.2 := by
  have noDuplicates : (first :: rest).Nodup := by
    rw [← incident]
    exact List.Nodup.filter _ List.nodup_range
  obtain ⟨ordered, permutation, law⟩ := cycle_order_from_first turn first rest noDuplicates cycle
  let part := (first :: ordered).zip (ordered ++ [first])
  have positions : part.map Prod.fst = first :: ordered := by
    simp [part, List.map_fst_zip]
  have corresponding : (part.map Prod.fst).Perm (first :: rest) := positions ▸ permutation.cons first
  refine ⟨part, ?_, corresponding, law⟩
  unfold ReducedFourVertex.vertexCycles
  rw [incident]
  apply List.mem_filterMap.mpr
  refine ⟨ordered, List.mem_permutations'.mpr permutation, ?_⟩
  change (if (decide (vertex < 4) || part.all (fun (i, j) => ds[i]!.edge != ds[j]!.edge))
    then some part else none) = some part
  by_cases vertexOld : vertex < 4
  · simp [vertexOld]
  · have allAlternating : part.all (fun (i, j) => ds[i]!.edge != ds[j]!.edge) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨i, j⟩ member
      have mapMem : i ∈ part.map Prod.fst := List.mem_map.mpr ⟨(i, j), member, rfl⟩
      have atVertex := corresponding.mem_iff.mp mapMem
      have result := alternates i atVertex (Nat.le_of_not_gt vertexOld)
      have eq : turn i = j := law (i, j) member
      rw [eq] at result
      exact bne_iff_ne.mpr result
    simp [vertexOld, allAlternating]

#print axioms reduced_vertex_cycle_contains

private abbrev incidentIndices (ds : Array ReducedFourVertex.Dart) (vertex : ℕ) : List ℕ :=
  (List.range ds.size).filter (fun i => ds[i]!.vertex == vertex)

private theorem mem_incident_indices (ds : Array ReducedFourVertex.Dart) (vertex i : ℕ) :
    i ∈ incidentIndices ds vertex ↔ i < ds.size ∧ ds[i]!.vertex = vertex := by
  simp

/-- Combining the enumerator's local choices represents a rotation that has one cycle
per used label and alternates at the internal labels. -/
theorem reduced_rotations_contains
    (ds : Array ReducedFourVertex.Dart) (turn : Equiv.Perm ℕ) (vertices : List ℕ)
    (distinct : vertices.Nodup)
    (uses : ∀ v ∈ vertices, (incidentIndices ds v) ≠ [])
    (oneCycle : ∀ v ∈ vertices, turn.IsCycleOn ((incidentIndices ds v).toFinset : Set ℕ))
    (alternates : ∀ v ∈ vertices, ∀ i ∈ incidentIndices ds v,
      4 ≤ v → ds[i]!.edge ≠ ds[turn i]!.edge) :
    ∃ table ∈ ReducedFourVertex.rotations ds vertices,
      (table.map Prod.fst).Nodup ∧
      (∀ i : ℕ, i < ds.size → ds[i]!.vertex ∈ vertices → (i, turn i) ∈ table) ∧
      ∀ pair ∈ table, pair.1 < ds.size ∧ ds[pair.1]!.vertex ∈ vertices ∧ turn pair.1 = pair.2 := by
  induction vertices with
  | nil =>
    refine ⟨[], by simp [ReducedFourVertex.rotations], by simp, ?_, ?_⟩
    · simp
    · simp
  | cons vertex tail ih =>
    have belongs : vertex ∈ vertex :: tail := by simp
    have notEmpty : incidentIndices ds vertex ≠ [] := uses vertex belongs
    cases incident : incidentIndices ds vertex with
    | nil => exact (notEmpty incident).elim
    | cons first rest =>
      have localCycle := oneCycle vertex belongs
      rw [incident] at localCycle
      have localAlternates (i : ℕ) (mem : i ∈ first :: rest) :
          4 ≤ vertex → ds[i]!.edge ≠ ds[turn i]!.edge := by
        exact alternates vertex belongs i (incident.symm ▸ mem)
      obtain ⟨part, partPresent, partInputs, turns⟩ :=
        reduced_vertex_cycle_contains ds vertex turn first rest incident localCycle localAlternates
      obtain ⟨other, otherPresent, otherNodup, otherComplete, otherOnly⟩ :=
        ih distinct.of_cons
          (fun v h => uses v (List.mem_cons_of_mem vertex h))
          (fun v h => oneCycle v (List.mem_cons_of_mem vertex h))
          (fun v h => alternates v (List.mem_cons_of_mem vertex h))
      have partOnly (pair : ℕ × ℕ) (mem : pair ∈ part) :
          pair.1 < ds.size ∧ ds[pair.1]!.vertex = vertex ∧ turn pair.1 = pair.2 := by
        have mapped : pair.1 ∈ part.map Prod.fst := List.mem_map.mpr ⟨pair, mem, rfl⟩
        have incidentMem : pair.1 ∈ incidentIndices ds vertex := by
          rw [incident]
          exact partInputs.mem_iff.mp mapped
        obtain ⟨bound, label⟩ := (mem_incident_indices ds vertex pair.1).1 incidentMem
        exact ⟨bound, label, turns pair mem⟩
      refine ⟨part ++ other, ?_, ?_, ?_, ?_⟩
      · change part ++ other ∈ (ReducedFourVertex.vertexCycles ds vertex).flatMap
          (fun cycle => (ReducedFourVertex.rotations ds tail).map (cycle ++ ·))
        exact List.mem_flatMap.mpr ⟨part, partPresent, List.mem_map.mpr ⟨other, otherPresent, rfl⟩⟩
      · rw [List.map_append, List.nodup_append]
        have originalNodup : (first :: rest).Nodup := by
          rw [← incident]
          exact List.Nodup.filter _ List.nodup_range
        refine ⟨partInputs.nodup_iff.mpr originalNodup, otherNodup, ?_⟩
        intro i inPart j inOther equal
        subst j
        obtain ⟨p, pMem, hp⟩ := List.mem_map.mp inPart
        obtain ⟨q, qMem, hq⟩ := List.mem_map.mp inOther
        have left := (partOnly p pMem).2.1
        have right := (otherOnly q qMem).2.1
        rw [hp] at left
        rw [hq, left] at right
        exact distinct.notMem right
      · intro i bounded covered
        apply List.mem_append.mpr
        rcases List.mem_cons.mp covered with equal | tailCovered
        · apply Or.inl
          have incidentMem := (mem_incident_indices ds vertex i).2 ⟨bounded, equal⟩
          rw [incident] at incidentMem
          obtain ⟨pair, member, firstEq⟩ := List.mem_map.mp (partInputs.mem_iff.mpr incidentMem)
          have pairEq : pair = (i, turn i) := Prod.ext firstEq (by
            have law := turns pair member
            rw [firstEq] at law
            exact law.symm)
          exact pairEq ▸ member
        · exact Or.inr (otherComplete i bounded tailCovered)
      · intro pair member
        rcases List.mem_append.mp member with here | beside
        · obtain ⟨bound, label, next⟩ := partOnly pair here
          exact ⟨bound, List.mem_cons.mpr (Or.inl label), next⟩
        · obtain ⟨bound, label, next⟩ := otherOnly pair beside
          exact ⟨bound, List.mem_cons_of_mem vertex label, next⟩

#print axioms reduced_rotations_contains

end ThrackleEnumeration
