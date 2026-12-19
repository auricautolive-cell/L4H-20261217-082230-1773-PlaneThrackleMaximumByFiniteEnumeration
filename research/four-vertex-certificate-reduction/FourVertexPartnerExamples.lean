import EdgeReindexing
import CrossingPartners
import PrivateFaceCompression
import CompressedFaceCount
import Mathlib.Data.Fin.VecNotation

private def fourPaths : Path30 4 4 := ![![0, 5, 6, 7, 8, 1], ![0, 9, 10, 11, 12, 2], ![0, 4, 13, 14, 15, 3], ![1, 4, 16, 17, 18, 2]]

private def rotationRows : Fin 4 → Fin 10 → Dart30 4 := ![
  ![(2, 0, false), (0, 1, false), (0, 0, true), (0, 2, false), (0, 1, true), (0, 3, false), (0, 2, true), (0, 4, false), (0, 3, true), (3, 0, false)],
  ![(0, 0, false), (1, 1, false), (1, 0, true), (1, 2, false), (1, 1, true), (1, 3, false), (1, 2, true), (1, 4, false), (1, 3, true), (3, 4, true)],
  ![(1, 0, false), (3, 0, true), (3, 1, false), (2, 2, false), (2, 1, true), (2, 3, false), (2, 2, true), (2, 4, false), (2, 3, true), (2, 4, true)],
  ![(0, 4, true), (2, 1, false), (2, 0, true), (3, 2, false), (3, 1, true), (3, 3, false), (3, 2, true), (3, 4, false), (3, 3, true), (1, 4, true)]
]

private def fourRotation (d : Dart30 4) : Dart30 4 :=
  rotationRows d.1 ⟨2 * d.2.1.val + d.2.2.toNat, by
    have hb : d.2.2.toNat ≤ 1 := by cases d.2.2 <;> decide
    omega⟩

theorem four_vertex_rotation_certificate : valid30 fourPaths fourRotation = true := by
  decide +kernel

open ThrackleEnumeration

example : ShareInternalLabel fourPaths 2 3 := by
  exact (shareInternalLabel_iff_disjoint four_vertex_rotation_certificate (by decide)).2
    (by unfold EndpointsDisjoint; decide +kernel)

example : ¬ ShareInternalLabel fourPaths 0 3 := by
  intro crossing
  exact (by unfold EndpointsDisjoint; decide +kernel : ¬ EndpointsDisjoint fourPaths 0 3)
    ((shareInternalLabel_iff_disjoint four_vertex_rotation_certificate (by decide)).1 crossing)

example : valid30
    (fun i => fourPaths ((Equiv.swap (0 : Fin 4) 3) i))
    (let darts := (Equiv.swap (0 : Fin 4) 3).prodCongr (Equiv.refl (Fin 5 × Bool))
     fun d => darts.symm (fourRotation (darts d))) = true := by
  exact valid_reindex_edges fourPaths fourRotation (Equiv.swap 0 3) four_vertex_rotation_certificate

example : ∀ j v, fourPaths j v = fourPaths 0 1 → j = 0 := by
  decide +kernel

example : fourRotation (0, 0, true) = (0, 1, false) ∧
    fourRotation (0, 1, false) = (0, 0, true) := by
  decide +kernel

example :
    ∃ (face : Equiv.Perm (Dart30 4)) (left right : Dart30 4) (different : right ≠ left),
      (∀ d, face d = fourRotation (across30 d)) ∧
      tail30 fourPaths left = 5 ∧ tail30 fourPaths right = 5 ∧
      (∀ x, tail30 fourPaths x = 5 → x = left ∨ x = right) ∧
      fourRotation left = right ∧ fourRotation right = left ∧
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        (suppressDart (suppressDart face left) ⟨right, different⟩))) =
        (Finset.univ.image (orbit30 (fun d => fourRotation (across30 d)))).card := by
  exact suppress_private_face_count four_vertex_rotation_certificate 0 1
    (by decide +kernel) (by decide +kernel)

private noncomputable def fourFace : Equiv.Perm (Dart30 4) :=
  Equiv.ofBijective (fun d => fourRotation (across30 d)) (by
    have injective : Function.Injective (fun d : Dart30 4 => fourRotation (across30 d)) := by
      unfold Function.Injective
      decide +kernel
    exact ⟨injective, Finite.surjective_of_injective injective⟩)

example : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
    (compressedFacePermutation fourPaths fourFace))) = 3 := by
  rw [compressed_face_count four_vertex_rotation_certificate fourFace (fun _ => rfl)]
  decide +kernel
