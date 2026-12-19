import ReducedFourVertex
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Basic

namespace ThrackleEnumeration

structure ReducedSegment where
  start : ℕ
  finish : ℕ
  edge : ℕ

def reducedSegments (edges : List ReducedFourVertex.Edge) : List ReducedSegment :=
  (ReducedFourVertex.paths edges).zipIdx.flatMap fun (path, edge) =>
    (path.zip path.tail).map fun (u, v) => ⟨u, v, edge⟩

private def orientedDarts (segment : ReducedSegment) : List ReducedFourVertex.Dart :=
  [⟨segment.start, segment.edge⟩, ⟨segment.finish, segment.edge⟩]

private theorem flatten_reduced_darts (edges : List ReducedFourVertex.Edge) :
    (ReducedFourVertex.darts edges).toList = (reducedSegments edges).flatMap orientedDarts := by
  simp [ReducedFourVertex.darts, reducedSegments, List.flatMap_assoc, List.flatMap_map, orientedDarts]

private theorem dartPair_length (segments : List ReducedSegment) :
    (segments.flatMap orientedDarts).length = 2 * segments.length := by
  induction segments with
  | nil => rfl
  | cons first tail ih =>
    simp only [List.flatMap_cons, List.length_append, orientedDarts, List.length_cons,
      List.length_nil, ih]
    omega

theorem reduced_dart_size (edges : List ReducedFourVertex.Edge) :
    (ReducedFourVertex.darts edges).size = 2 * (reducedSegments edges).length := by
  have flat := congrArg List.length (flatten_reduced_darts edges)
  simpa only [Array.length_toList, dartPair_length] using flat

private theorem dartPair_get (segments : List ReducedSegment) (i : ℕ) (h : i < segments.length) :
    (segments.flatMap orientedDarts)[2 * i]'(by rw [dartPair_length]; omega) =
      ⟨segments[i].start, segments[i].edge⟩ ∧
    (segments.flatMap orientedDarts)[2 * i + 1]'(by rw [dartPair_length]; omega) =
      ⟨segments[i].finish, segments[i].edge⟩ := by
  induction segments generalizing i with
  | nil => simp at h
  | cons first tail ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      have within : i < tail.length := Nat.lt_of_succ_lt_succ h
      have original := ih i within
      constructor
      · exact original.1
      · exact original.2

/-- Each compressed segment occupies two consecutive entries in the enumerator's dart array. -/
theorem reduced_dart_pair (edges : List ReducedFourVertex.Edge)
    (i : ℕ) (h : i < (reducedSegments edges).length) :
    (ReducedFourVertex.darts edges)[2 * i]'(by rw [reduced_dart_size]; omega) =
      ⟨(reducedSegments edges)[i].start, (reducedSegments edges)[i].edge⟩ ∧
    (ReducedFourVertex.darts edges)[2 * i + 1]'(by rw [reduced_dart_size]; omega) =
      ⟨(reducedSegments edges)[i].finish, (reducedSegments edges)[i].edge⟩ := by
  simpa [← flatten_reduced_darts edges] using dartPair_get (reducedSegments edges) i h

theorem reduced_dart_reversal (i : ℕ) :
    ReducedFourVertex.reverseDart (2 * i) = 2 * i + 1 ∧
    ReducedFourVertex.reverseDart (2 * i + 1) = 2 * i := by
  have leftParity : (2 * i) % 2 = 0 := by omega
  have rightParity : (2 * i + 1) % 2 = 1 := by omega
  simp [ReducedFourVertex.reverseDart, leftParity, rightParity]

/-- The enumerator places each segment's forward dart immediately before its reverse. -/
def reducedDartNumber (edges : List ReducedFourVertex.Edge) :
    (Fin (reducedSegments edges).length × Bool) ≃ Fin (ReducedFourVertex.darts edges).size :=
  ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr
      ((Nat.mul_comm _ 2).trans (reduced_dart_size edges).symm)))

theorem reducedDartNumber_val (edges : List ReducedFourVertex.Edge)
    (segment : Fin (reducedSegments edges).length) (backwards : Bool) :
    (reducedDartNumber edges (segment, backwards)).val = 2 * segment.val + backwards.toNat := by
  cases backwards <;> simp [reducedDartNumber, finProdFinEquiv, finTwoEquiv, Nat.add_comm]

theorem reducedDartNumber_reverse (edges : List ReducedFourVertex.Edge)
    (segment : Fin (reducedSegments edges).length) (backwards : Bool) :
    ReducedFourVertex.reverseDart (reducedDartNumber edges (segment, backwards)).val =
      (reducedDartNumber edges (segment, !backwards)).val := by
  rw [reducedDartNumber_val, reducedDartNumber_val]
  cases backwards
  · exact (reduced_dart_reversal segment.val).1
  · exact (reduced_dart_reversal segment.val).2

#print axioms reduced_dart_pair
#print axioms reduced_dart_reversal
#print axioms reducedDartNumber_reverse

end ThrackleEnumeration
