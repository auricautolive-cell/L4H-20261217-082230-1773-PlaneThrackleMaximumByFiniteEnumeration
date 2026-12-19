import RetainedDartPosition

namespace ThrackleEnumeration

open Equiv

private theorem retained_head_last {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) (i : Fin m) :
    ∃ first last : Fin (retainedPositions w i).length,
      first.val = 0 ∧ last.val + 1 = (retainedPositions w i).length ∧
      (retainedPositions w i).get first = 0 ∧
      (retainedPositions w i).get last = Fin.last (m + 1) := by
  obtain ⟨starts, ends⟩ := endpoint_positions valid i
  obtain ⟨first, startEq⟩ := List.mem_iff_get.mp starts
  obtain ⟨last, endEq⟩ := List.mem_iff_get.mp ends
  have order := retained_sorted w i
  refine ⟨first, last, ?_, ?_, startEq, endEq⟩
  · by_contra! nonzero
    have earlier : (⟨0, by have := first.isLt; omega⟩ : Fin (retainedPositions w i).length) < first :=
      Nat.pos_of_ne_zero nonzero
    have below := order earlier
    rw [startEq] at below
    exact (Nat.not_lt_zero _) below
  · by_contra! notLast
    have nextBound : last.val + 1 < (retainedPositions w i).length := by
      have := last.isLt
      omega
    have later : last < (⟨last.val + 1, nextBound⟩ : Fin (retainedPositions w i).length) :=
      Nat.lt_succ_self _
    have above := order later
    rw [endEq] at above
    exact Nat.not_lt_of_ge (Nat.le_of_lt_succ ((retainedPositions w i).get
      ⟨last.val + 1, nextBound⟩).isLt) above

/-- A direction along a segment between two consecutive retained positions. -/
def CompressedDirection {n m : ℕ} (w : Path30 n m) :=
  Σ i : Fin m, Fin ((retainedPositions w i).length - 1) × Bool

private theorem compressedIndex_bound {n m : ℕ} {w : Path30 n m}
    (d : CompressedDirection w) :
    d.2.1.val + d.2.2.toNat < (retainedPositions w d.1).length := by
  have bound := d.2.1.isLt
  have bit : d.2.2.toNat ≤ 1 := by cases d.2.2 <;> decide
  omega

/-- The starting position of an oriented segment in the compressed row. -/
noncomputable def compressedTailPosition {n m : ℕ} {w : Path30 n m}
    (d : CompressedDirection w) : Fin (m + 2) :=
  (retainedPositions w d.1).get ⟨d.2.1.val + d.2.2.toNat, compressedIndex_bound d⟩

private noncomputable def compressedToRetained {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (d : CompressedDirection w) : RetainedDirection w := by
  let positions := retainedPositions w d.1
  let index : Fin positions.length := ⟨d.2.1.val + d.2.2.toNat, by
    have bound := d.2.1.isLt
    have bit : d.2.2.toNat ≤ 1 := by cases d.2.2 <;> decide
    change d.2.1.val < positions.length - 1 at bound
    omega⟩
  refine ⟨d.1, compressedTailPosition d, d.2.2, List.get_mem _ _, ?_⟩
  change if d.2.2 then 0 < (positions.get index).val else (positions.get index).val < m + 1
  obtain ⟨first, last, firstZero, lastEnd, starts, ends⟩ := retained_head_last valid d.1
  have order := retained_sorted w d.1
  cases side : d.2.2
  · have bound : index < last := by
      have small := d.2.1.isLt
      change d.2.1.val < positions.length - 1 at small
      change last.val + 1 = positions.length at lastEnd
      change d.2.1.val + d.2.2.toNat < last.val
      simp only [side, Bool.toNat_false, Nat.add_zero]
      omega
    have below := order bound
    rw [ends] at below
    change (positions.get index).val < m + 1
    exact below
  · have bound : first < index := by
      change first.val < d.2.1.val + d.2.2.toNat
      simp only [firstZero, side, Bool.toNat_true]
      omega
    have above := order bound
    rw [starts] at above
    change 0 < (positions.get index).val
    exact above

private theorem compressedToRetained_injective {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) :
    Function.Injective (compressedToRetained valid) := by
  rintro ⟨i, s, b⟩ ⟨j, t, c⟩ eq
  have sameEdge : i = j := congrArg RetainedDirection.edge eq
  subst j
  have sameSide : b = c := congrArg RetainedDirection.backwards eq
  subst c
  have samePosition :
      (retainedPositions w i).get ⟨s.val + b.toNat, by
        have bound := s.isLt
        have bit : b.toNat ≤ 1 := by cases b <;> decide
        omega⟩ =
      (retainedPositions w i).get ⟨t.val + b.toNat, by
        have bound := t.isLt
        have bit : b.toNat ≤ 1 := by cases b <;> decide
        omega⟩ := congrArg RetainedDirection.position eq
  have sameIx := (retained_sorted w i).injective samePosition
  have sameNat := congrArg Fin.val sameIx
  have sameSegment : s = t := Fin.ext (Nat.add_right_cancel sameNat)
  subst t
  rfl

private theorem compressedToRetained_surjective {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) :
    Function.Surjective (compressedToRetained valid) := by
  rintro ⟨i, u, b, member, intoEdge⟩
  obtain ⟨first, last, firstZero, lastEnd, starts, ends⟩ := retained_head_last valid i
  obtain ⟨index, atIndex⟩ := List.mem_iff_get.mp member
  have ordered := retained_sorted w i
  have indexLt := index.isLt
  cases b
  · have notLast : index ≠ last := by
      intro eq
      rw [eq, ends] at atIndex
      change u.val < m + 1 at intoEdge
      rw [← atIndex] at intoEdge
      exact (Nat.lt_irrefl (m + 1)) intoEdge
    have indexValNe : index.val ≠ last.val := fun eq => notLast (Fin.ext eq)
    let segment : Fin ((retainedPositions w i).length - 1) := ⟨index.val, by omega⟩
    refine ⟨⟨i, segment, false⟩, ?_⟩
    have samePos :
        (retainedPositions w i).get ⟨segment.val + false.toNat, by exact indexLt⟩ = u := atIndex
    change RetainedDirection.mk i ((retainedPositions w i).get ⟨segment.val + false.toNat, _⟩)
      false _ _ = RetainedDirection.mk i u false member intoEdge
    simp only [samePos]
  · have notFirst : index ≠ first := by
      intro eq
      rw [eq, starts] at atIndex
      change 0 < u.val at intoEdge
      rw [← atIndex] at intoEdge
      exact Nat.lt_irrefl 0 intoEdge
    have indexValNe : index.val ≠ 0 := by
      intro eq
      exact notFirst (Fin.ext (eq.trans firstZero.symm))
    let segment : Fin ((retainedPositions w i).length - 1) := ⟨index.val - 1, by omega⟩
    refine ⟨⟨i, segment, true⟩, ?_⟩
    have sameIndex : segment.val + true.toNat = index.val := by
      change index.val - 1 + 1 = index.val
      omega
    have samePos : (retainedPositions w i).get
        ⟨segment.val + true.toNat, by rw [sameIndex]; exact indexLt⟩ = u := by
      exact (congrArg (retainedPositions w i).get (Fin.ext sameIndex)).trans atIndex
    change RetainedDirection.mk i ((retainedPositions w i).get ⟨segment.val + true.toNat, _⟩)
      true _ _ = RetainedDirection.mk i u true member intoEdge
    simp only [samePos]

/-- The original retained darts are in bijection with the directed compressed segments. -/
noncomputable def retainedDartCompression {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) :
    RetainedDart w ≃ CompressedDirection w :=
  (retainedDartDirection w).trans
    (Equiv.ofBijective (compressedToRetained valid)
      ⟨compressedToRetained_injective valid, compressedToRetained_surjective valid⟩).symm

theorem retainedDartCompression_agrees {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (d : RetainedDart w) :
    let compressed := retainedDartCompression valid d
    compressed.1 = d.val.1 ∧ compressed.2.2 = d.val.2.2 ∧
      compressedTailPosition compressed = tailPosition d.val := by
  let target := retainedDartDirection w d
  let fromCompressed := Equiv.ofBijective (compressedToRetained valid)
    ⟨compressedToRetained_injective valid, compressedToRetained_surjective valid⟩
  have same := fromCompressed.apply_symm_apply target
  change compressedToRetained valid (retainedDartCompression valid d) = target at same
  exact ⟨congrArg RetainedDirection.edge same, congrArg RetainedDirection.backwards same,
    congrArg RetainedDirection.position same⟩

#print axioms retainedDartCompression
#print axioms retainedDartCompression_agrees

end ThrackleEnumeration
