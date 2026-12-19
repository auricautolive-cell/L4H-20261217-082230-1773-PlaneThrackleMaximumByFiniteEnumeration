import CompressedDartPosition
import CompressedFaceStep
import RetainedCertificateRotation

namespace ThrackleEnumeration

open Equiv

def reverseCompressedDirection {n m : ℕ} (w : Path30 n m) : Perm (CompressedDirection w) where
  toFun d := ⟨d.1, d.2.1, !d.2.2⟩
  invFun d := ⟨d.1, d.2.1, !d.2.2⟩
  left_inv := by rintro ⟨i, s, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨i, s, b⟩; cases b <;> rfl

/-- Reverse a segment whose only interior positions are private subdivision labels. -/
noncomputable def compressedEdgeReversal {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) :
    Perm (RetainedDart w) :=
  (retainedDartCompression valid).symm.permCongrHom (reverseCompressedDirection w)

private def directedPosition {m : ℕ} (backwards : Bool) (position : Fin (m + 2)) : ℕ :=
  if backwards then m + 1 - position.val else position.val

private theorem directedPosition_injective {m : ℕ} (backwards : Bool) :
    Function.Injective (@directedPosition m backwards) := by
  intro a b equal
  have boundA := a.isLt
  have boundB := b.isLt
  apply Fin.ext
  cases backwards
  · exact equal
  · change m + 1 - a.val = m + 1 - b.val at equal
    omega

private theorem directedStart {m : ℕ} (d : Dart30 m) :
    directedPosition d.2.2 (tailPosition d) = m - segmentsRemaining d := by
  obtain ⟨i, s, b⟩ := d
  have bound := s.isLt
  cases b
  · change s.val = m - (m - s.val)
    omega
  · change m + 1 - (s.val + 1) = m - s.val
    omega

private theorem directedArrival {m : ℕ} (d : Dart30 m) :
    directedPosition d.2.2 (tailPosition (across30 d)) = m - segmentsRemaining d + 1 := by
  obtain ⟨i, s, b⟩ := d
  have bound := s.isLt
  cases b
  · change s.val + 1 = m - (m - s.val) + 1
    omega
  · change m + 1 - s.val = m - s.val + 1
    omega

private theorem retainedPositions_between {n m : ℕ} {w : Path30 n m} (i : Fin m)
    (lo hi : Fin (retainedPositions w i).length) (adjacent : hi.val = lo.val + 1)
    (u : Fin (m + 2)) (kept : u ∈ retainedPositions w i)
    (above : (retainedPositions w i).get lo < u)
    (below : u < (retainedPositions w i).get hi) : False := by
  obtain ⟨slot, eq⟩ := List.mem_iff_get.mp kept
  rw [← eq] at above below
  have ordered := retained_sorted w i
  have after : lo < slot := (ordered.lt_iff_lt).1 above
  have before : slot < hi := (ordered.lt_iff_lt).1 below
  change lo.val < slot.val at after
  change slot.val < hi.val at before
  omega

private theorem compressed_neighbor {n m : ℕ} {w : Path30 n m} (q : CompressedDirection w) :
    let other := reverseCompressedDirection w q
    directedPosition q.2.2 (compressedTailPosition q) <
      directedPosition q.2.2 (compressedTailPosition other) ∧
    ∀ u : Fin (m + 2), u ∈ retainedPositions w q.1 →
      directedPosition q.2.2 (compressedTailPosition q) < directedPosition q.2.2 u →
      directedPosition q.2.2 u < directedPosition q.2.2 (compressedTailPosition other) →
      False := by
  obtain ⟨i, s, b⟩ := q
  have bound := s.isLt
  let positions := retainedPositions w i
  change s.val < positions.length - 1 at bound
  let lo : Fin positions.length := ⟨s.val, by omega⟩
  let hi : Fin positions.length := ⟨s.val + 1, by omega⟩
  have increasing : positions.get lo < positions.get hi :=
    retained_sorted w i (show lo.val < hi.val from Nat.lt_succ_self _)
  cases b
  · change (positions.get lo).val < (positions.get hi).val ∧
      ∀ u : Fin (m + 2), u ∈ positions → (positions.get lo).val < u.val →
        u.val < (positions.get hi).val → False
    exact ⟨increasing, fun u keep above below =>
      retainedPositions_between i lo hi rfl u keep above below⟩
  · change m + 1 - (positions.get hi).val < m + 1 - (positions.get lo).val ∧
      ∀ u : Fin (m + 2), u ∈ positions → m + 1 - (positions.get hi).val < m + 1 - u.val →
        m + 1 - u.val < m + 1 - (positions.get lo).val → False
    have lowBound := (positions.get lo).isLt
    have highBound := (positions.get hi).isLt
    change (positions.get lo).val < (positions.get hi).val at increasing
    refine ⟨by omega, ?_⟩
    intro u keep above below
    have uBound := u.isLt
    exact retainedPositions_between i lo hi rfl u keep (show (positions.get lo).val < u.val by omega)
      (show u.val < (positions.get hi).val by omega)

private theorem dart_eq_of_position {m : ℕ} (d e : Dart30 m)
    (edge : d.1 = e.1) (side : d.2.2 = e.2.2) (position : tailPosition d = tailPosition e) :
    d = e := by
  obtain ⟨i, s, b⟩ := d
  obtain ⟨j, t, c⟩ := e
  change i = j at edge
  change b = c at side
  subst j
  subst c
  have slots := congrArg Fin.val position
  have segments : s = t := by
    apply Fin.ext
    cases b
    · exact slots
    · change s.val + 1 = t.val + 1 at slots
      omega
  rw [segments]

/-- After private positions are suppressed, the compressed face step is reversal followed
by the original rotation at the next retained label. -/
theorem compressed_face_is_reverse_turn {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (face : Perm (Dart30 m)) (step : ∀ d, face d = r (across30 d)) (d : RetainedDart w) :
    compressedFacePermutation w face d = retainedRotation valid (compressedEdgeReversal valid d) := by
  let compression := retainedDartCompression valid
  let start := compression d
  let reverse := compressedEdgeReversal valid d
  have reverseCompression : compression reverse = reverseCompressedDirection w start := by
    change compression (compression.symm (reverseCompressedDirection w start)) = _
    exact compression.apply_symm_apply _
  have startCoordinates := retainedDartCompression_agrees valid d
  change start.1 = d.val.1 ∧ start.2.2 = d.val.2.2 ∧
    compressedTailPosition start = tailPosition d.val at startCoordinates
  have reverseCoordinates := retainedDartCompression_agrees valid reverse
  change (compression reverse).1 = reverse.val.1 ∧ (compression reverse).2.2 = reverse.val.2.2 ∧
    compressedTailPosition (compression reverse) = tailPosition reverse.val at reverseCoordinates
  rw [reverseCompression] at reverseCoordinates
  have neighbor := compressed_neighbor start
  dsimp only at neighbor
  rw [startCoordinates.2.2, reverseCoordinates.2.2, startCoordinates.2.1, startCoordinates.1] at neighbor
  obtain ⟨steps, incoming, positive, row, side, distance, kept, skipped, final⟩ :=
    compressed_face_step valid face step d
  have arrival :
      directedPosition d.val.2.2 (tailPosition (across30 incoming)) =
      directedPosition d.val.2.2 (tailPosition d.val) + steps := by
    rw [← side, directedArrival, side, directedStart]
    have within (x : Dart30 m) : segmentsRemaining x ≤ m := by
      obtain ⟨k, j, b⟩ := x
      have bound := j.isLt
      cases b
      · change m - j.val ≤ m
        omega
      · change j.val ≤ m
        omega
    have bound := within d.val
    omega
  have keepIncoming : tailPosition (across30 incoming) ∈ retainedPositions w d.val.1 := by
    apply (mem_retainedPositions w _ _).2
    change ¬ PrivateLabel w (w incoming.1 (tailPosition (across30 incoming))) at kept
    simpa only [row] using kept
  let baseline := directedPosition d.val.2.2 (tailPosition d.val)
  let arrivalAt := directedPosition d.val.2.2 (tailPosition (across30 incoming))
  let otherAt := directedPosition d.val.2.2 (tailPosition reverse.val)
  have nextBeyond : baseline < otherAt := neighbor.1
  have agrees : arrivalAt = otherAt := by
    rcases lt_trichotomy arrivalAt otherAt with earlier | equal | later
    · exact (neighbor.2 _ keepIncoming (by change baseline < arrivalAt; omega) earlier).elim
    · exact equal
    · let j := otherAt - baseline - 1
      have prior : j + 1 < steps := by
        dsimp [j]
        change arrivalAt = baseline + steps at arrival
        omega
      obtain ⟨through, sameRow, sameSide, moves, privateHere⟩ := skipped j prior
      have throughAt : directedPosition d.val.2.2 (tailPosition (across30 through)) = otherAt := by
        rw [← sameSide, directedArrival]
        have original := directedStart d.val
        change baseline = _ at original
        have baselineBound : segmentsRemaining d.val ≤ m := by
          obtain ⟨i, s, b⟩ := d.val
          have bound := s.isLt
          cases b
          · change m - s.val ≤ m
            omega
          · change s.val ≤ m
            omega
        dsimp [j] at moves
        omega
      have position := directedPosition_injective d.val.2.2 throughAt
      have reverseEdge : reverse.val.1 = d.val.1 := reverseCoordinates.1.symm.trans startCoordinates.1
      exact (reverse.property (show PrivateLabel w (w reverse.val.1 (tailPosition reverse.val)) from by
        change PrivateLabel w (w through.1 (tailPosition (across30 through))) at privateHere
        simpa only [sameRow, position, reverseEdge] using privateHere)).elim
  have position := directedPosition_injective d.val.2.2 agrees
  have paired : across30 incoming = reverse.val := by
    apply dart_eq_of_position
    · exact row.trans (reverseCoordinates.1.symm.trans startCoordinates.1).symm
    · change (!incoming.2.2) = reverse.val.2.2
      rw [side]
      exact (congrArg Bool.not startCoordinates.2.1).symm.trans reverseCoordinates.2.1
    · exact position
  apply Subtype.ext
  exact final.trans (congrArg r paired)

#print axioms compressed_face_is_reverse_turn

end ThrackleEnumeration
