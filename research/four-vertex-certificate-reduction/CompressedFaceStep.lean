import CompressedFaceCount

namespace ThrackleEnumeration

open Equiv

/-- The compressed face step traverses one compressed edge and then applies the old vertex rotation.
The incoming dart stays on the same oriented original row, and every earlier segment arrives at a
private label. -/
theorem compressed_face_step {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) (face : Perm (Dart30 m))
    (faceStep : ∀ d, face d = r (across30 d))
    (start : {d : Dart30 m // ¬ PrivateLabel w (tail30 w d)}) :
    ∃ (steps : ℕ) (incoming : Dart30 m),
      0 < steps ∧ incoming.1 = start.val.1 ∧ incoming.2.2 = start.val.2.2 ∧
      segmentsRemaining incoming + (steps - 1) = segmentsRemaining start.val ∧
      (¬ PrivateLabel w (tail30 w (across30 incoming))) ∧
      (∀ j : ℕ, j + 1 < steps →
        ∃ through : Dart30 m,
          through.1 = start.val.1 ∧ through.2.2 = start.val.2.2 ∧
          segmentsRemaining through + j = segmentsRemaining start.val ∧
          PrivateLabel w (tail30 w (across30 through))) ∧
      (compressedFacePermutation w face start).val = r (across30 incoming) := by
  classical
  obtain ⟨steps, positive, returns, noEarlier⟩ :=
    first_return_spec face (fun d => ¬ PrivateLabel w (tail30 w d)) start
  let walk (j : ℕ) := (face ^ j) start.val
  have next (j : ℕ) : walk (j + 1) = r (across30 (walk j)) := by
    unfold walk
    rw [pow_succ', Perm.mul_apply, faceStep]
  have privateBefore (j : ℕ) (earlier : j + 1 < steps) :
      PrivateLabel w (tail30 w (across30 (walk j))) := by
    have after : PrivateLabel w (tail30 w (walk (j + 1))) :=
      Classical.byContradiction (noEarlier (j + 1) (Nat.succ_pos j) earlier)
    rw [next j, next_rotation_tail valid] at after
    exact after
  have before (j : ℕ) (earlier : j < steps) :
      (walk j).1 = start.val.1 ∧ (walk j).2.2 = start.val.2.2 ∧
        segmentsRemaining (walk j) + j = segmentsRemaining start.val := by
    induction j with
    | zero => simp [walk]
    | succ j ih =>
      have previous := ih (Nat.lt_of_succ_lt earlier)
      have advances := private_face_step valid (walk j) (privateBefore j earlier)
      rw [next j]
      obtain ⟨row, direction, distance⟩ := advances
      refine ⟨row.trans previous.1, direction.trans previous.2.1, ?_⟩
      have beforeDistance := previous.2.2
      omega
  let last := steps - 1
  have lastLt : last < steps := by dsimp [last]; omega
  have reached : last + 1 = steps := by dsimp [last]; omega
  have terminal : (compressedFacePermutation w face start).val = r (across30 (walk last)) := by
    unfold compressedFacePermutation
    rw [returns, ← next last]
    rw [reached]
  have retained : ¬ PrivateLabel w (tail30 w (across30 (walk last))) := by
    have condition := (compressedFacePermutation w face start).property
    rw [terminal, next_rotation_tail valid] at condition
    exact condition
  obtain ⟨row, direction, distance⟩ := before last lastLt
  refine ⟨steps, walk last, positive, row, direction, distance, retained, ?_, terminal⟩
  intro j earlier
  obtain ⟨row, direction, distance⟩ := before j (Nat.lt_of_succ_lt earlier)
  exact ⟨walk j, row, direction, distance, privateBefore j earlier⟩

#print axioms compressed_face_step

end ThrackleEnumeration
