import ReducedFaceMarking

namespace ThrackleEnumeration

private def graph : List ReducedFourVertex.Edge := [(0, 1), (0, 2), (0, 3), (1, 2)]

private def enumeratedDarts := ReducedFourVertex.darts graph

private def vertexLabels := (enumeratedDarts.toList.map ReducedFourVertex.Dart.vertex).eraseDups

private def chosenRotation : ReducedFourVertex.Rotation :=
  ((ReducedFourVertex.rotations enumeratedDarts vertexLabels).find?
    (fun r => ReducedFourVertex.faceCount enumeratedDarts r == 3)).getD []

private def table : Array ℕ :=
  chosenRotation.foldl (fun acc (i, j) => acc.set! i j) (Array.replicate enumeratedDarts.size 0)

private theorem next_in_bounds : ∀ d : Fin enumeratedDarts.size,
    ReducedFourVertex.nextFace table d.val < enumeratedDarts.size := by
  decide +kernel

private def faceStep (d : Fin enumeratedDarts.size) : Fin enumeratedDarts.size :=
  ⟨ReducedFourVertex.nextFace table d.val, next_in_bounds d⟩

private noncomputable def exampleFace : Equiv.Perm (Fin enumeratedDarts.size) :=
  Equiv.ofBijective faceStep (by
    have injective : Function.Injective faceStep := by
      unfold Function.Injective
      decide +kernel
    exact ⟨injective, Finite.surjective_of_injective injective⟩)

example : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid exampleFace)) = 3 := by
  rw [← reduced_face_count chosenRotation exampleFace (fun _ => rfl)]
  decide +kernel

end ThrackleEnumeration
