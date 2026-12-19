import CompressedDartPosition
import CompressedEdgeReversal
import FlattenedListIndex
import FourVertexPathMatch
import ReducedDartOrder
import Mathlib.Logic.Equiv.Prod

namespace ThrackleEnumeration

open Equiv

private def segmentRows (edges : List ReducedFourVertex.Edge) : List (List ReducedSegment) :=
  (ReducedFourVertex.paths edges).zipIdx.map fun (path, edge) =>
    (path.zip path.tail).map fun (u, v) => ⟨u, v, edge⟩

private theorem segmentRows_flatten (edges : List ReducedFourVertex.Edge) :
    (segmentRows edges).flatten = reducedSegments edges := rfl

private theorem segmentRows_length (edges : List ReducedFourVertex.Edge) :
    (segmentRows edges).length = edges.length := by
  simp [segmentRows, ReducedFourVertex.paths]

private theorem segmentRows_get {m : ℕ}
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m) (i : Fin m) :
    let row := (segmentRows edges).get (finCongr ((segmentRows_length edges).trans length).symm i)
    let path := (ReducedFourVertex.paths edges).get
      ⟨i.val, by simp [ReducedFourVertex.paths, length]⟩
    row = (path.zip path.tail).map (fun (u, v) => ⟨u, v, i.val⟩) := by
  dsimp only
  have inRows : i.val < (segmentRows edges).length := by
    rw [segmentRows_length, length]
    exact i.isLt
  change (segmentRows edges)[i.val]'inRows = _
  simp [segmentRows, List.get_eq_getElem]

private theorem segmentRows_match {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i)
    (i : Fin m) :
    let index := finCongr ((segmentRows_length edges).trans length).symm i
    ((segmentRows edges).get index).length = (retainedPositions w i).length - 1 := by
  dsimp only
  rw [segmentRows_get edges length i, List.length_map, List.length_zip, List.length_tail]
  have identify := normalized_path_matches_enumerator valid edges length rowsMatch i
    (by simp [ReducedFourVertex.paths, length])
  have pathLength := congrArg List.length identify
  simp only [List.length_map] at pathLength
  change (retainedPositions w i).length =
    ((ReducedFourVertex.paths edges).get ⟨i.val, by simp [ReducedFourVertex.paths, length]⟩).length at pathLength
  rw [← pathLength]
  omega

private noncomputable def fourVertexSegmentNumber {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i) :
    (Σ i : Fin m, Fin ((retainedPositions w i).length - 1)) ≃ Fin (reducedSegments edges).length :=
  let toRow := finCongr ((segmentRows_length edges).trans length).symm
  let toSegment := Equiv.sigmaCongr toRow (fun i =>
    finCongr (segmentRows_match valid edges length rowsMatch i).symm)
  let flatten := (flattenedListIndex (segmentRows edges)).trans
    (finCongr (congrArg List.length (segmentRows_flatten edges)))
  toSegment.trans flatten

/-- Number the retained darts in the exact order used by `ReducedFourVertex.darts`. -/
noncomputable def fourVertexDartNumbering {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i) :
    RetainedDart w ≃ Fin (ReducedFourVertex.darts edges).size :=
  (retainedDartCompression valid).trans
    ((Equiv.sigmaProdDistrib (fun i : Fin m => Fin ((retainedPositions w i).length - 1)) Bool).symm.trans
      (((fourVertexSegmentNumber valid edges length rowsMatch).prodCongr (Equiv.refl Bool)).trans
        (reducedDartNumber edges)))

private theorem fourVertexSegmentNumber_get {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i)
    (i : Fin m) (s : Fin ((retainedPositions w i).length - 1)) :
    let segment := fourVertexSegmentNumber valid edges length rowsMatch ⟨i, s⟩
    let positions := retainedPositions w i
    have below : s.val < positions.length - 1 := s.isLt
    (reducedSegments edges).get segment =
      ⟨normalizedLabel w (w i (positions.get ⟨s.val, by omega⟩)),
       normalizedLabel w (w i (positions.get ⟨s.val + 1, by omega⟩)), i.val⟩ := by
  dsimp only
  let row := finCongr ((segmentRows_length edges).trans length).symm i
  let column := finCongr (segmentRows_match valid edges length rowsMatch i).symm s
  have flattened := flattenedListIndex_get (segmentRows edges) row column
  change (reducedSegments edges).get
    (fourVertexSegmentNumber valid edges length rowsMatch ⟨i, s⟩) = _ at flattened
  rw [flattened]
  let paths := ReducedFourVertex.paths edges
  have pathBound : i.val < paths.length := by simp [paths, ReducedFourVertex.paths, length]
  let path := paths.get ⟨i.val, pathBound⟩
  let positions := retainedPositions w i
  have rowEq : (segmentRows edges).get row =
      (path.zip path.tail).map (fun (u, v) => ⟨u, v, i.val⟩) :=
    segmentRows_get edges length i
  have pathEq : positions.map (fun u => normalizedLabel w (w i u)) = path :=
    normalized_path_matches_enumerator valid edges length rowsMatch i pathBound
  have rowBound : s.val < ((path.zip path.tail).map (fun (u, v) => ReducedSegment.mk u v i.val)).length := by
    rw [← rowEq]
    exact column.isLt
  have slotBound := s.isLt
  have present (k : ℕ) (h : k < positions.length) :
      path[k]'(by rw [← pathEq, List.length_map]; exact h) =
        normalizedLabel w (w i positions[k]) := by
    have observed := List.getElem_map (fun u => normalizedLabel w (w i u))
      (l := positions) (i := k) (h := by simpa only [List.length_map] using h)
    simpa only [pathEq] using observed
  have rowValue :
      ((segmentRows edges).get row).get column =
        ((path.zip path.tail).map (fun (u, v) => ReducedSegment.mk u v i.val))[s.val] :=
    List.getElem_of_eq rowEq column.isLt
  rw [rowValue, List.getElem_map, List.getElem_zip, List.getElem_tail]
  have startBound : s.val < positions.length := by
    change s.val < positions.length - 1 at slotBound
    omega
  have finishBound : s.val + 1 < positions.length := by
    change s.val < positions.length - 1 at slotBound
    omega
  rw [present s.val startBound, present (s.val + 1) finishBound]
  rfl

/-- The integer-indexed dart has the original edge and the canonical number of its tail. -/
theorem fourVertexDartNumbering_entry {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i)
    (d : RetainedDart w) :
    let numbered := fourVertexDartNumbering valid edges length rowsMatch d
    (ReducedFourVertex.darts edges)[numbered.val] =
      ⟨normalizedLabel w (tail30 w d.val), d.val.1.val⟩ := by
  dsimp only
  change (ReducedFourVertex.darts edges)[(fourVertexDartNumbering valid edges length rowsMatch d).val] =
    ⟨normalizedLabel w (w d.val.1 (tailPosition d.val)), d.val.1.val⟩
  let compressed := retainedDartCompression valid d
  let segment := fourVertexSegmentNumber valid edges length rowsMatch ⟨compressed.1, compressed.2.1⟩
  have coordinates := retainedDartCompression_agrees valid d
  change compressed.1 = d.val.1 ∧ compressed.2.2 = d.val.2.2 ∧
    compressedTailPosition compressed = tailPosition d.val at coordinates
  have positions := fourVertexSegmentNumber_get valid edges length rowsMatch compressed.1 compressed.2.1
  change (reducedSegments edges).get segment = _ at positions
  have pair := reduced_dart_pair edges segment.val segment.isLt
  have index :
      (fourVertexDartNumbering valid edges length rowsMatch d).val =
        2 * segment.val + compressed.2.2.toNat :=
    reducedDartNumber_val edges segment compressed.2.2
  cases side : compressed.2.2
  · simp only [side, Bool.toNat_false, Nat.add_zero] at index
    have dart := pair.1
    change (ReducedFourVertex.darts edges)[2 * segment.val] =
      ⟨((reducedSegments edges).get segment).start, ((reducedSegments edges).get segment).edge⟩ at dart
    simp only [positions] at dart
    have start :
        (retainedPositions w compressed.1).get ⟨compressed.2.1.val, by
          have bound := compressed.2.1.isLt
          omega⟩ = tailPosition d.val := by
      simpa only [compressedTailPosition, side, Bool.toNat_false, Nat.add_zero] using coordinates.2.2
    simpa only [index, start, coordinates.1] using dart
  · simp only [side, Bool.toNat_true] at index
    have dart := pair.2
    change (ReducedFourVertex.darts edges)[2 * segment.val + 1] =
      ⟨((reducedSegments edges).get segment).finish, ((reducedSegments edges).get segment).edge⟩ at dart
    simp only [positions] at dart
    have start :
        (retainedPositions w compressed.1).get ⟨compressed.2.1.val + 1, by
          have bound := compressed.2.1.isLt
          omega⟩ = tailPosition d.val := by
      simpa only [compressedTailPosition, side, Bool.toNat_true] using coordinates.2.2
    simpa only [index, start, coordinates.1] using dart

/-- The enumerator's even-odd reversal is exactly compressed edge reversal. -/
theorem fourVertexDartNumbering_reverse {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i)
    (d : RetainedDart w) :
    let numbers := fourVertexDartNumbering valid edges length rowsMatch
    ReducedFourVertex.reverseDart (numbers d).val =
      (numbers (compressedEdgeReversal valid d)).val := by
  dsimp only
  let compression := retainedDartCompression valid
  let compressed := compression d
  have flipped : compression (compressedEdgeReversal valid d) =
      reverseCompressedDirection w compressed := by
    change compression (compression.symm (reverseCompressedDirection w compressed)) = _
    exact compression.apply_symm_apply _
  let chart := fourVertexSegmentNumber valid edges length rowsMatch
  let number (x : CompressedDirection w) :=
    reducedDartNumber edges (chart ⟨x.1, x.2.1⟩, x.2.2)
  change ReducedFourVertex.reverseDart (number (compression d)).val =
    (number (compression (compressedEdgeReversal valid d))).val
  rw [flipped]
  exact reducedDartNumber_reverse edges (chart ⟨compressed.1, compressed.2.1⟩) compressed.2.2

#print axioms fourVertexDartNumbering
#print axioms fourVertexDartNumbering_entry
#print axioms fourVertexDartNumbering_reverse

end ThrackleEnumeration
