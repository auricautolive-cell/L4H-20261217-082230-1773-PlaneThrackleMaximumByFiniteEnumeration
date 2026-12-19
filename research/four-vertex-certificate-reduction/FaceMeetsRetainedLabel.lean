import PrivateSubdivisionRotation

namespace ThrackleEnumeration

def PrivateLabel {n m : ℕ} (w : Path30 n m) (label : Label30 n m) : Prop :=
  n ≤ label.val ∧ ∀ i j u v, w i u = label → w j v = label → i = j

def segmentsRemaining {m : ℕ} (d : Dart30 m) : ℕ :=
  if d.2.2 then d.2.1.val else m - d.2.1.val

theorem next_rotation_tail {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) (d : Dart30 m) : tail30 w (r d) = tail30 w d := by
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have appears : r d ∈ orbit30 r d := by
    unfold orbit30
    have pos : 0 < m := Nat.zero_lt_of_lt d.1.isLt
    refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr ?_, by simp⟩
    exact Nat.succ_lt_succ (Nat.mul_pos (Nat.mul_pos (by decide) pos) (Nat.succ_pos m))
  exact ((valid.2.2.2.2.2.2.1 d (r d)).2 appears).symm

/-- A face step at a private subdivision label advances one segment on the same path. -/
theorem private_face_step {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) (d : Dart30 m)
    (privateTail : PrivateLabel w (tail30 w (across30 d))) :
    let next := r (across30 d)
    next.1 = d.1 ∧ next.2.2 = d.2.2 ∧
      segmentsRemaining next + 1 = segmentsRemaining d := by
  let incoming := across30 d
  let position : Fin (m + 2) :=
    if incoming.2.2 then incoming.2.1.succ else incoming.2.1.castSucc
  have tailAtPosition : tail30 w incoming = w d.1 position := rfl
  have oneRow (j : Fin m) (v : Fin (m + 2)) (h : w j v = w d.1 position) : j = d.1 :=
    privateTail.2 j d.1 v position (h.trans tailAtPosition.symm) tailAtPosition.symm
  have internal : n ≤ (w d.1 position).val := tailAtPosition ▸ privateTail.1
  obtain ⟨left, right, leftRow, rightRow, leftSide, rightSide, leftTail, rightTail, only,
    rotateL, rotateR⟩ := private_label_rotation valid d.1 position internal oneRow
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have adjacent : left.2.1.succ = right.2.1.castSucc := valid.1 d.1 _ _ (by
    simpa [tail30, leftSide, rightSide, leftRow, rightRow] using leftTail.trans rightTail.symm)
  have values := congrArg (fun x : Fin (m + 2) => x.val) adjacent
  change left.2.1.val + 1 = right.2.1.val at values
  rcases only incoming tailAtPosition with leftEq | rightEq
  · have turn := (congrArg r leftEq).trans rotateL
    have side : d.2.2 = false := by
      have swapped := (congrArg (fun x : Dart30 m => x.2.2) leftEq).trans leftSide
      change (!d.2.2) = true at swapped
      simpa using swapped
    have segment := congrArg (fun x : Dart30 m => x.2.1.val) leftEq
    change d.2.1.val = left.2.1.val at segment
    have below := right.2.1.isLt
    change (r incoming).1 = d.1 ∧ (r incoming).2.2 = d.2.2 ∧
      segmentsRemaining (r incoming) + 1 = segmentsRemaining d
    rw [turn]
    refine ⟨rightRow, rightSide.trans side.symm, ?_⟩
    simp [segmentsRemaining, rightSide, side]
    omega
  · have turn := (congrArg r rightEq).trans rotateR
    have side : d.2.2 = true := by
      have swapped := (congrArg (fun x : Dart30 m => x.2.2) rightEq).trans rightSide
      change (!d.2.2) = false at swapped
      simpa using swapped
    have segment := congrArg (fun x : Dart30 m => x.2.1.val) rightEq
    change d.2.1.val = right.2.1.val at segment
    change (r incoming).1 = d.1 ∧ (r incoming).2.2 = d.2.2 ∧
      segmentsRemaining (r incoming) + 1 = segmentsRemaining d
    rw [turn]
    refine ⟨leftRow, leftSide.trans side.symm, ?_⟩
    simp [segmentsRemaining, leftSide, side]
    omega

/-- Every frozen face walk reaches a dart whose tail will survive suppression of private labels. -/
theorem face_reaches_retained_label {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) (d : Dart30 m) :
    ∃ k ≤ segmentsRemaining d + 1,
      ¬ PrivateLabel w (tail30 w (((fun x => r (across30 x))^[k]) d)) := by
  classical
  by_contra! allPrivate
  let face : Dart30 m → Dart30 m := fun x => r (across30 x)
  have bound (k : ℕ) (within : k ≤ segmentsRemaining d + 1) :
      k + segmentsRemaining ((face^[k]) d) ≤ segmentsRemaining d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have boundBefore := ih (by omega)
      have nextPrivate : PrivateLabel w (tail30 w (face ((face^[k]) d))) := by
        simpa only [Function.iterate_succ_apply'] using allPrivate (k + 1) within
      have incomingPrivate : PrivateLabel w (tail30 w (across30 ((face^[k]) d))) :=
        next_rotation_tail valid (across30 ((face^[k]) d)) ▸ nextPrivate
      have drops := (private_face_step valid ((face^[k]) d) incomingPrivate).2.2
      rw [Function.iterate_succ_apply']
      change segmentsRemaining (face ((face^[k]) d)) + 1 = _ at drops
      omega
  have impossible := bound (segmentsRemaining d + 1) (by rfl)
  omega

#print axioms face_reaches_retained_label

end ThrackleEnumeration
