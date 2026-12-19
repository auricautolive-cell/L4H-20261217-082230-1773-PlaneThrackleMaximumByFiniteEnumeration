import ReducedVertexCycles
import ReducedFaceMarking

namespace ThrackleEnumeration

open Equiv

private theorem table_lookup (turn : ℕ → ℕ) (rows : ReducedFourVertex.Rotation)
    (allRows : ∀ p ∈ rows, turn p.1 = p.2) (initial : Array ℕ)
    (dart : ℕ) (bound : dart < initial.size)
    (defined : initial[dart]! = turn dart ∨ (dart, turn dart) ∈ rows) :
    (rows.foldl (fun table (i, j) => table.set! i j) initial)[dart]! = turn dart := by
  induction rows generalizing initial with
  | nil => simpa using defined
  | cons row rows ih =>
    have law := allRows row List.mem_cons_self
    have allTail (p : ℕ × ℕ) (h : p ∈ rows) := allRows p (List.mem_cons_of_mem row h)
    let modified := initial.set! row.1 row.2
    have stillBound : dart < modified.size := by
      simpa only [modified, Array.size_set!] using bound
    have retained : modified[dart]! = turn dart ∨ (dart, turn dart) ∈ rows := by
      by_cases same : row.1 = dart
      · have atDart : modified[dart]! = row.2 := by
          change (initial.set! row.1 row.2)[dart]! = row.2
          rw [same, Array.getElem!_set!_self initial dart row.2 bound]
        exact Or.inl (atDart.trans (same ▸ law).symm)
      · have unchanged : modified[dart]! = initial[dart]! :=
          Array.getElem!_set!_ne initial row.1 dart row.2 same
        rcases defined with saved | willWrite
        · exact Or.inl (unchanged.trans saved)
        · rcases List.mem_cons.mp willWrite with pairEq | after
          · exact (same (congrArg Prod.fst pairEq).symm).elim
          · exact Or.inr after
    exact ih allTail modified stillBound retained

/-- Tables enumerated by `rotations` give the intended face step when edge reversal agrees
with the enumerator's integer pairing. -/
theorem reduced_numbered_face_count
    (ds : Array ReducedFourVertex.Dart) (turn : Perm ℕ) (vertices : List ℕ)
    (distinct : vertices.Nodup)
    (uses : ∀ v ∈ vertices, ((List.range ds.size).filter (fun i => ds[i]!.vertex == v)) ≠ [])
    (covers : ∀ i : ℕ, i < ds.size → ds[i]!.vertex ∈ vertices)
    (oneCycle : ∀ v ∈ vertices, turn.IsCycleOn
      (((List.range ds.size).filter (fun i => ds[i]!.vertex == v)).toFinset : Set ℕ))
    (alternates : ∀ v ∈ vertices, ∀ i ∈ (List.range ds.size).filter (fun i => ds[i]!.vertex == v),
      4 ≤ v → ds[i]!.edge ≠ ds[turn i]!.edge)
    (reverse : Perm (Fin ds.size))
    (reverseStep : ∀ d : Fin ds.size, ReducedFourVertex.reverseDart d.val = (reverse d).val)
    (face : Perm (Fin ds.size))
    (faceStep : ∀ d : Fin ds.size, (face d).val = turn (reverse d).val) :
    ∃ rows ∈ ReducedFourVertex.rotations ds vertices,
      ReducedFourVertex.faceCount ds rows = Nat.card (Quotient (Perm.SameCycle.setoid face)) := by
  obtain ⟨rows, listed, _, complete, valid⟩ :=
    reduced_rotations_contains ds turn vertices distinct uses oneCycle alternates
  refine ⟨rows, listed, reduced_face_count rows face ?_⟩
  intro d
  unfold ReducedFourVertex.nextFace
  rw [reverseStep, faceStep]
  apply table_lookup turn rows (fun p h => (valid p h).2.2)
  · simp
  · exact Or.inr (complete (reverse d).val (reverse d).isLt
      (covers (reverse d).val (reverse d).isLt))

#print axioms reduced_numbered_face_count

end ThrackleEnumeration
