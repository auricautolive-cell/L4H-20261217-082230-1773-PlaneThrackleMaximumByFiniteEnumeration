import FaceMeetsRetainedLabel
import FirstReturnPermutation
import FaceSubdivision

namespace ThrackleEnumeration

open Equiv

/-- The face walk on surviving darts jumps over all removed private labels. -/
noncomputable def compressedFacePermutation {n m : ℕ} (w : Path30 n m)
    (face : Perm (Dart30 m)) : Perm {d : Dart30 m // ¬ PrivateLabel w (tail30 w d)} := by
  classical
  exact firstReturnPermutation face _

/-- Suppressing all private labels at once preserves the face count in the frozen Euler test. -/
theorem compressed_face_count {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) (face : Perm (Dart30 m))
    (faceStep : ∀ d, face d = r (across30 d)) :
    Nat.card (Quotient (Perm.SameCycle.setoid (compressedFacePermutation w face))) =
      (Finset.univ.image (orbit30 (fun d => r (across30 d)))).card := by
  classical
  have meets (d : Dart30 m) :
      ∃ x, (¬ PrivateLabel w (tail30 w x)) ∧ face.SameCycle x d := by
    obtain ⟨k, _, reaches⟩ := face_reaches_retained_label valid d
    have asFunction : (face : Dart30 m → Dart30 m) = fun d => r (across30 d) :=
      funext faceStep
    have iterates (steps : ℕ) : ((face : Dart30 m → Dart30 m)^[steps]) d = (face ^ steps) d := by
      induction steps with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', pow_succ', Perm.mul_apply, ih]
    rw [← asFunction, iterates k] at reaches
    refine ⟨(face ^ k) d, reaches, Perm.SameCycle.symm ?_⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast]⟩
  have compression := firstReturnCycles face (fun d => ¬ PrivateLabel w (tail30 w d)) meets
  have toFrozen := compression.trans (ThrackleFaceSubdivision.frozenFacesEquiv face).symm
  unfold compressedFacePermutation
  rw [Nat.card_congr toFrozen, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [show (face : Dart30 m → Dart30 m) = fun d => r (across30 d) from funext faceStep]

#print axioms compressed_face_count

end ThrackleEnumeration
