import Target

namespace ThrackleEnumeration

private theorem iterate_fixed {m : ℕ} (r : Dart30 m → Dart30 m) (d : Dart30 m)
    (fixed : r d = d) (k : ℕ) : (r^[k]) d = d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, fixed]

private theorem next_mem_orbit {m : ℕ} (r : Dart30 m → Dart30 m) (d : Dart30 m) :
    r d ∈ orbit30 r d := by
  unfold orbit30
  apply Finset.mem_image.mpr
  refine ⟨1, Finset.mem_range.mpr ?_, by simp⟩
  have nonzero : 0 < m := Nat.zero_lt_of_lt d.1.isLt
  exact Nat.succ_lt_succ (Nat.mul_pos (Nat.mul_pos (by decide) nonzero) (Nat.succ_pos m))

private theorem rotates_to_other {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (sameOrbit : ∀ d e, tail30 w d = tail30 w e ↔ e ∈ orbit30 r d)
    (d e : Dart30 m) (distinct : d ≠ e) (same : tail30 w d = tail30 w e)
    (only : ∀ x, tail30 w x = tail30 w d → x = d ∨ x = e) :
    r d = e := by
  have next := ((sameOrbit d (r d)).2 (next_mem_orbit r d)).symm
  rcases only (r d) next with fixed | done
  · obtain ⟨k, _, occurs⟩ := Finset.mem_image.mp ((sameOrbit d e).1 same)
    exact (distinct ((iterate_fixed r d fixed k).symm.trans occurs)).elim
  · exact done

/-- The two darts at a label occurring at one internal position form a two-cycle. -/
theorem private_label_rotation {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) (i : Fin m) (u : Fin (m + 2))
    (internal : n ≤ (w i u).val)
    (oneRow : ∀ j v, w j v = w i u → j = i) :
    ∃ (left right : Dart30 m), left.1 = i ∧ right.1 = i ∧
      left.2.2 = true ∧ right.2.2 = false ∧
      tail30 w left = w i u ∧ tail30 w right = w i u ∧
      (∀ x, tail30 w x = w i u → x = left ∨ x = right) ∧
      r left = right ∧ r right = left := by
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  obtain ⟨injects, endpoints, _, _, _, _, sameOrbit, _, _⟩ := valid
  have notStart : u ≠ 0 := fun eq => (Nat.not_lt_of_ge internal) ((endpoints i u).2 (Or.inl eq))
  have notEnd : u ≠ Fin.last (m + 1) :=
    fun eq => (Nat.not_lt_of_ge internal) ((endpoints i u).2 (Or.inr eq))
  have uPositive : 0 < u.val := by
    by_contra! zero
    exact notStart (Fin.ext (Nat.le_zero.mp zero))
  have uBelow : u.val < m + 1 := by
    have diff : u.val ≠ m + 1 := fun eq => notEnd (Fin.ext eq)
    omega
  let leftSegment : Fin (m + 1) := ⟨u.val - 1, by omega⟩
  let rightSegment : Fin (m + 1) := ⟨u.val, uBelow⟩
  let left : Dart30 m := (i, leftSegment, true)
  let right : Dart30 m := (i, rightSegment, false)
  have leftPosition : leftSegment.succ = u := Fin.ext (by
    change u.val - 1 + 1 = u.val
    omega)
  have rightPosition : rightSegment.castSucc = u := Fin.ext rfl
  have leftTail : tail30 w left = w i u := by
    change w i leftSegment.succ = w i u
    rw [leftPosition]
  have rightTail : tail30 w right = w i u := by
    change w i rightSegment.castSucc = w i u
    rw [rightPosition]
  have distinct : left ≠ right := fun eq => Bool.noConfusion (congrArg (fun d => d.2.2) eq)
  have only (x : Dart30 m) (h : tail30 w x = w i u) : x = left ∨ x = right := by
    obtain ⟨j, segment, side⟩ := x
    cases side
    · change w j segment.castSucc = w i u at h
      have sameRow := oneRow j _ h
      subst j
      have equal : segment.castSucc = u := injects i _ _ h
      have indexEq : segment = rightSegment :=
        Fin.ext (congrArg (fun pos : Fin (m + 2) => pos.val) (equal.trans rightPosition.symm))
      right
      change (i, segment, false) = (i, rightSegment, false)
      rw [indexEq]
    · change w j segment.succ = w i u at h
      have sameRow := oneRow j _ h
      subst j
      have equal : segment.succ = u := injects i _ _ h
      have indexEq : segment = leftSegment := by
        have values := congrArg Fin.val (equal.trans leftPosition.symm)
        apply Fin.ext
        change segment.val + 1 = leftSegment.val + 1 at values
        omega
      left
      change (i, segment, true) = (i, leftSegment, true)
      rw [indexEq]
  refine ⟨left, right, rfl, rfl, rfl, rfl, leftTail, rightTail, only, ?_, ?_⟩
  · exact rotates_to_other sameOrbit left right distinct (leftTail.trans rightTail.symm)
      (fun x h => only x (h.trans leftTail))
  · exact rotates_to_other sameOrbit right left (Ne.symm distinct) (rightTail.trans leftTail.symm)
      (fun x h => (only x (h.trans rightTail)).symm)

#print axioms private_label_rotation

end ThrackleEnumeration
