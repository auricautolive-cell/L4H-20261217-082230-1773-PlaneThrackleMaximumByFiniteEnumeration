import RetainedDartPosition
import FaceSubdivision

namespace ThrackleEnumeration

open Equiv

private theorem frozenRotation_injective {n m : ℕ} {w : Path30 n m}
    {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) : Function.Injective r := by
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  exact valid.2.2.2.2.2.1

/-- The frozen rotation is a permutation of the original darts. -/
noncomputable def certificateRotation {n m : ℕ} {w : Path30 n m}
    {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) : Perm (Dart30 m) :=
  let injective := frozenRotation_injective valid
  Equiv.ofBijective r ⟨injective, Finite.surjective_of_injective injective⟩

/-- Retention is constant around each local rotation cycle. -/
noncomputable def retainedRotation {n m : ℕ} {w : Path30 n m}
    {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) : Perm (RetainedDart w) :=
  (certificateRotation valid).subtypePerm fun d => by
    change (¬ PrivateLabel w (tail30 w (r d))) ↔ ¬ PrivateLabel w (tail30 w d)
    rw [next_rotation_tail valid]

theorem retainedRotation_apply {n m : ℕ} {w : Path30 n m}
    {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) (d : RetainedDart w) :
    (retainedRotation valid d).val = r d.val := rfl

/-- The retained rotation has exactly one cycle at each tail label. -/
theorem retainedRotation_cycle_iff {n m : ℕ} {w : Path30 n m}
    {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) (d e : RetainedDart w) :
    (retainedRotation valid).SameCycle d e ↔ tail30 w d.val = tail30 w e.val := by
  have frozen := valid
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at frozen
  have restrict : (retainedRotation valid).SameCycle d e ↔
      (certificateRotation valid).SameCycle d.val e.val := by
    unfold retainedRotation
    exact Perm.sameCycle_subtypePerm
  refine restrict.trans
    ((ThrackleFaceSubdivision.mem_orbit30_iff_sameCycle (certificateRotation valid) d.val e.val).symm.trans ?_)
  exact (frozen.2.2.2.2.2.2.1 d.val e.val).symm

/-- At a retained internal label, consecutive darts come from different original edges. -/
theorem retainedRotation_alternates {n m : ℕ} {w : Path30 n m}
    {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) (d : RetainedDart w)
    (internal : n ≤ (tail30 w d.val).val) :
    (retainedRotation valid d).val.1 ≠ d.val.1 := by
  let u := tailPosition d.val
  have keep : u ∈ retainedPositions w d.val.1 := (mem_retainedPositions w _ _).2 d.property
  have inside : n ≤ (w d.val.1 u).val := internal
  obtain ⟨j, v, different, shared⟩ := (retained_internal_iff_shared w _ _ inside).1 keep
  have frozen := valid
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at frozen
  have vInside : n ≤ (w j v).val := by
    rw [← shared]
    exact inside
  have vNotLast : v ≠ Fin.last (m + 1) := fun eq =>
    (Nat.not_lt_of_ge vInside) ((frozen.2.1 j v).2 (Or.inr eq))
  have vBeforeLast : v.val < m + 1 := by
    have bound := v.isLt
    have distinct : v.val ≠ m + 1 := fun eq => vNotLast (Fin.ext eq)
    omega
  let e : Dart30 m := (j, ⟨v.val, vBeforeLast⟩, false)
  have equal : tail30 w d.val = tail30 w e := by
    change w d.val.1 u = w j (Fin.castSucc ⟨v.val, vBeforeLast⟩)
    exact shared
  exact frozen.2.2.2.2.2.2.2.1 d.val e different internal equal

#print axioms retainedRotation_cycle_iff
#print axioms retainedRotation_alternates

end ThrackleEnumeration
