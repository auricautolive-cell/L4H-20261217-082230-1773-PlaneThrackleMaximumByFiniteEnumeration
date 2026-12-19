import PrivateSubdivisionRotation
import SuppressDart

namespace ThrackleEnumeration

open Equiv ThrackleFaceSubdivision

private theorem distinct_dart_tails {n m : ℕ} (w : Path30 n m)
    (injects : ∀ i u v, w i u = w i v → u = v) (d : Dart30 m) :
    tail30 w (across30 d) ≠ tail30 w d := by
  obtain ⟨i, segment, forward⟩ := d
  cases forward <;> intro same
  · change w i segment.succ = w i segment.castSucc at same
    have positions := congrArg (fun x : Fin (m + 2) => x.val) (injects i _ _ same)
    change segment.val + 1 = segment.val at positions
    omega
  · change w i segment.castSucc = w i segment.succ at same
    have positions := congrArg (fun x : Fin (m + 2) => x.val) (injects i _ _ same)
    change segment.val = segment.val + 1 at positions
    omega

private theorem cycle_count_after_two {D : Type*} [Fintype D] [DecidableEq D]
    (face : Perm D) (left right : D) (different : right ≠ left)
    (leftMoves : face left ≠ left)
    (rightAvoids : face right ≠ left) (rightMoves : face right ≠ right) :
    let leftRemoved := suppressDart face left
    let bothRemoved := suppressDart leftRemoved ⟨right, different⟩
    Nat.card (Quotient (Perm.SameCycle.setoid bothRemoved)) =
      Nat.card (Quotient (Perm.SameCycle.setoid face)) := by
  dsimp only
  have staysNonfixed : suppressDart face left ⟨right, different⟩ ≠ ⟨right, different⟩ := by
    intro fixed
    have values := congrArg Subtype.val fixed
    rw [suppressDart_apply, ite_eq_right rightAvoids] at values
    exact rightMoves values
  let first := faceCyclesAfterSuppressDart face left leftMoves
  let second := faceCyclesAfterSuppressDart (suppressDart face left) ⟨right, different⟩ staysNonfixed
  exact Nat.card_congr (first.trans second).symm

/-- Suppressing a private subdivision point leaves the number of frozen face orbits unchanged. -/
theorem suppress_private_face_count {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) (i : Fin m) (u : Fin (m + 2))
    (internal : n ≤ (w i u).val) (oneRow : ∀ j v, w j v = w i u → j = i) :
    ∃ (face : Perm (Dart30 m)) (left right : Dart30 m) (different : right ≠ left),
      (∀ d, face d = r (across30 d)) ∧
      tail30 w left = w i u ∧ tail30 w right = w i u ∧
      (∀ x, tail30 w x = w i u → x = left ∨ x = right) ∧
      r left = right ∧ r right = left ∧
      (let bothRemoved := suppressDart (suppressDart face left) ⟨right, different⟩
       Nat.card (Quotient (Perm.SameCycle.setoid bothRemoved)) =
         (Finset.univ.image (orbit30 (fun d => r (across30 d)))).card) := by
  classical
  obtain ⟨left, right, _, _, leftSide, rightSide, leftTail, rightTail, only, rotateL, rotateR⟩ :=
    private_label_rotation valid i u internal oneRow
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  obtain ⟨injects, _, _, _, _, injectiveR, _, _, _⟩ := valid
  let rotation := Equiv.ofBijective r ⟨injectiveR, Finite.surjective_of_injective injectiveR⟩
  let reverse : Perm (Dart30 m) := (show Function.Involutive (@across30 m) from by
    rintro ⟨edge, segment, side⟩
    cases side <;> rfl).toPerm across30
  let face := reverse.trans rotation
  have explicitFace (d : Dart30 m) : face d = r (across30 d) := rfl
  have different : right ≠ left := by
    intro same
    rw [same, leftSide] at rightSide
    contradiction
  have leftMoves : face left ≠ left := by
    intro fixed
    have turn : r (across30 left) = r right := (explicitFace left).symm.trans (fixed.trans rotateR.symm)
    exact distinct_dart_tails w injects left
      (by rw [injectiveR _ _ turn, leftTail, rightTail])
  have rightAvoids : face right ≠ left := by
    intro moves
    have turn : r (across30 right) = r right := (explicitFace right).symm.trans (moves.trans rotateR.symm)
    exact distinct_dart_tails w injects right (congrArg (tail30 w) (injectiveR _ _ turn))
  have rightMoves : face right ≠ right := by
    intro fixed
    have turn : r (across30 right) = r left := (explicitFace right).symm.trans (fixed.trans rotateL.symm)
    exact distinct_dart_tails w injects right
      (by rw [injectiveR _ _ turn, leftTail, rightTail])
  refine ⟨face, left, right, different, explicitFace, leftTail, rightTail, only, rotateL, rotateR, ?_⟩
  dsimp only
  rw [cycle_count_after_two face left right different leftMoves rightAvoids rightMoves]
  rw [Nat.card_congr (frozenFacesEquiv face).symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

#print axioms suppress_private_face_count

end ThrackleEnumeration
