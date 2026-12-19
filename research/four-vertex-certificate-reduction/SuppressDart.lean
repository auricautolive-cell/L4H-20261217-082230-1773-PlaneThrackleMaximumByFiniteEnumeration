import FaceSubdivision

namespace ThrackleEnumeration

open Equiv ThrackleFaceSubdivision

variable {D : Type*} [DecidableEq D]

private theorem insert_removed (f : Perm (Option D)) (before : D)
    (visits : f (some before) = none) :
    insertDart f.removeNone before = f := by
  have after := f.removeNone_none visits
  apply Equiv.ext
  intro x
  cases x with
  | none =>
    rw [← after]
    simp [insertDart]
  | some x =>
    by_cases isBefore : x = before
    · subst x
      simp [insertDart, visits]
    · have survives : f (some x) ≠ none := by
        intro eq
        exact isBefore (Option.some.inj (f.injective (eq.trans visits.symm)))
      have same : some (f.removeNone x) = f (some x) :=
        f.removeNone_some (Option.ne_none_iff_exists'.mp survives)
      have different : some (f.removeNone x) ≠ some (f.removeNone before) :=
        fun eq => isBefore (f.removeNone.injective (Option.some.inj eq))
      change swap (some (f.removeNone before)) none (some (f.removeNone x)) = f (some x)
      rw [swap_apply_of_ne_of_ne different (Option.some_ne_none _)]
      exact same

/-- Delete a dart that is reached from a surviving dart in its face cycle. -/
def faceCyclesAfterRemoval [Fintype D] (f : Perm (Option D)) (before : D)
    (visits : f (some before) = none) :
    Quotient (Perm.SameCycle.setoid f) ≃
      Quotient (Perm.SameCycle.setoid f.removeNone) := by
  have sameType := congrArg (fun g : Perm (Option D) => Quotient (Perm.SameCycle.setoid g))
    (insert_removed f before visits)
  exact (Equiv.cast sameType.symm).trans (faceCyclesAfterInsertion f.removeNone before)

/-- Suppress a distinguished dart in a permutation on an arbitrary type. -/
def suppressDart (f : Perm D) (deleted : D) : Perm {d : D // d ≠ deleted} :=
  let names := optionSubtypeNe deleted
  (names.symm.permCongrHom f).removeNone

theorem suppressDart_apply (f : Perm D) (deleted : D) (x : {d : D // d ≠ deleted}) :
    (suppressDart f deleted x).val = if f x.val = deleted then f deleted else f x.val := by
  let names := optionSubtypeNe deleted
  let numbered := names.symm.permCongrHom f
  change (numbered.removeNone x).val = _
  split_ifs with visits
  · have reaches : numbered (some x) = none := by
      change names.symm (f x.val) = none
      rw [visits, optionSubtypeNe_symm_self]
    have skips := congrArg names (numbered.removeNone_none reaches)
    change (numbered.removeNone x).val = names (names.symm (f deleted)) at skips
    simpa only [apply_symm_apply] using skips
  · have retained : numbered (some x) = some ⟨f x.val, visits⟩ :=
      optionSubtypeNe_symm_of_ne visits
    have remains := congrArg names (numbered.removeNone_some ⟨_, retained⟩)
    rw [retained] at remains
    exact remains

private def faceCyclesPermCongr {A B : Type*} (names : A ≃ B) (f : Perm A) :
    Quotient (Perm.SameCycle.setoid f) ≃
      Quotient (Perm.SameCycle.setoid (names.permCongrHom f)) := by
  apply Quotient.congr names
  intro x y
  change (∃ i : ℤ, (f ^ i) x = y) ↔ (∃ i : ℤ, (names.permCongrHom f ^ i) (names x) = names y)
  apply exists_congr
  intro i
  rw [← map_zpow]
  simp

/-- A deleted dart's face cycle survives whenever it contains another dart. -/
def faceCyclesAfterSuppressDart [Fintype D] (f : Perm D) (deleted : D)
    (moves : f deleted ≠ deleted) :
    Quotient (Perm.SameCycle.setoid f) ≃
      Quotient (Perm.SameCycle.setoid (suppressDart f deleted)) := by
  let names := optionSubtypeNe deleted
  let numbered := names.symm.permCongrHom f
  have predecessorSurvives : f.symm deleted ≠ deleted := by
    intro fixed
    exact moves ((congrArg f fixed).symm.trans (f.apply_symm_apply deleted))
  let predecessor : {d : D // d ≠ deleted} := ⟨f.symm deleted, predecessorSurvives⟩
  have visits : numbered (some predecessor) = none := by
    change names.symm (f (f.symm deleted)) = none
    rw [f.apply_symm_apply, optionSubtypeNe_symm_self]
  exact (faceCyclesPermCongr names.symm f).trans (faceCyclesAfterRemoval numbered predecessor visits)

#print axioms faceCyclesAfterRemoval
#print axioms suppressDart_apply
#print axioms faceCyclesAfterSuppressDart

end ThrackleEnumeration
