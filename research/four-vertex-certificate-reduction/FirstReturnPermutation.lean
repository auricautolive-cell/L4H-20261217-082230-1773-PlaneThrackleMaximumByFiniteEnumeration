import Mathlib.GroupTheory.Perm.Cycle.Factors

namespace ThrackleEnumeration

open Equiv

variable {D : Type*} [Fintype D]

private theorem positiveReturn (f : Perm D) {keep : D → Prop} (x : Subtype keep) :
    ∃ k : ℕ, 0 < k ∧ keep ((f ^ k) x.val) := by
  refine ⟨orderOf f, orderOf_pos f, ?_⟩
  simpa [pow_orderOf_eq_one] using x.property

private noncomputable def returnTime (f : Perm D) {keep : D → Prop} [DecidablePred keep]
    (x : Subtype keep) : ℕ :=
  Nat.find (positiveReturn f x)

private theorem returnTime_pos (f : Perm D) {keep : D → Prop} [DecidablePred keep]
    (x : Subtype keep) :
    0 < returnTime f x := (Nat.find_spec (positiveReturn f x)).1

private theorem returnTime_le (f : Perm D) {keep : D → Prop} [DecidablePred keep] (x : Subtype keep)
    {k : ℕ} (positive : 0 < k) (returns : keep ((f ^ k) x.val)) :
    returnTime f x ≤ k := Nat.find_min' (positiveReturn f x) ⟨positive, returns⟩

private noncomputable def nextRetained (f : Perm D) {keep : D → Prop} [DecidablePred keep]
    (x : Subtype keep) : Subtype keep :=
  ⟨(f ^ returnTime f x) x.val, (Nat.find_spec (positiveReturn f x)).2⟩

private theorem nextRetained_injective (f : Perm D) {keep : D → Prop} [DecidablePred keep] :
    Function.Injective (nextRetained f (keep := keep)) := by
  intro x y equality
  have images : (f ^ returnTime f x) x.val = (f ^ returnTime f y) y.val :=
    congrArg Subtype.val equality
  have timesLe (a b : Subtype keep)
      (images : (f ^ returnTime f a) a.val = (f ^ returnTime f b) b.val) :
      returnTime f b ≤ returnTime f a := by
    by_contra! later
    let diff := returnTime f b - returnTime f a
    have pos : 0 < diff := by dsimp [diff]; omega
    have total : returnTime f a + diff = returnTime f b := by dsimp [diff]; omega
    have reaches : (f ^ diff) b.val = a.val := by
      apply (f ^ returnTime f a).injective
      rw [← Perm.mul_apply, ← pow_add, total, images]
    have minTime := returnTime_le f b pos (reaches.symm ▸ a.property)
    have previousPositive := returnTime_pos f a
    dsimp [diff] at minTime
    omega
  have sameTime := Nat.le_antisymm (timesLe y x images.symm) (timesLe x y images)
  rw [sameTime] at images
  exact Subtype.ext ((f ^ returnTime f y).injective images)

/-- The next retained position along the cycle, even when the cycle has only one retained position. -/
noncomputable def firstReturnPermutation (f : Perm D) (keep : D → Prop) [DecidablePred keep] :
    Perm (Subtype keep) :=
  ofBijective (nextRetained f) ⟨nextRetained_injective f,
    Finite.surjective_of_injective (nextRetained_injective f)⟩

theorem first_return_spec (f : Perm D) (keep : D → Prop) [DecidablePred keep] (x : Subtype keep) :
    ∃ k : ℕ, 0 < k ∧ (firstReturnPermutation f keep x).val = (f ^ k) x.val ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ keep ((f ^ j) x.val) := by
  refine ⟨returnTime f x, returnTime_pos f x, rfl, ?_⟩
  intro j positive earlier kept
  exact (Nat.not_le_of_gt earlier) (returnTime_le f x positive kept)

theorem first_return_same_cycle (f : Perm D) (keep : D → Prop) [DecidablePred keep]
    (x y : Subtype keep) :
    (firstReturnPermutation f keep).SameCycle x y ↔ f.SameCycle x.val y.val := by
  let g := firstReturnPermutation f keep
  have step (a : Subtype keep) : f.SameCycle a.val (g a).val := by
    refine ⟨(returnTime f a : ℤ), ?_⟩
    rw [zpow_natCast]
    rfl
  constructor
  · intro same
    obtain ⟨k, hk⟩ := same.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => exact Perm.SameCycle.rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (step ((g ^ k) x))
  · intro same
    obtain ⟨k, hk⟩ := same.exists_nat_pow_eq
    have transfers (k : ℕ) : ∀ a b : Subtype keep,
        (f ^ k) a.val = b.val → g.SameCycle a b := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro a b eq
        by_cases zero : k = 0
        · subst k
          exact (Subtype.ext eq).sameCycle g
        · have nonzero : 0 < k := Nat.pos_of_ne_zero zero
          have early := returnTime_le f a nonzero (eq.symm ▸ b.property)
          have pos := returnTime_pos f a
          let diff := k - returnTime f a
          have smaller : diff < k := by dsimp [diff]; omega
          have total : diff + returnTime f a = k := by dsimp [diff]; omega
          have reaches : (f ^ diff) (g a).val = b.val := by
            change (f ^ diff) ((f ^ returnTime f a) a.val) = b.val
            rw [← Perm.mul_apply, ← pow_add, total]
            exact eq
          have first : g.SameCycle a (g a) :=
            Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl
          exact first.trans (ih diff smaller (g a) b reaches)
    exact transfers k x y hk

/-- If each original cycle meets the retained subset, restricting to the first returns preserves
all face cycles. -/
noncomputable def firstReturnCycles (f : Perm D) (keep : D → Prop) [DecidablePred keep]
    (meets : ∀ x, ∃ y, keep y ∧ f.SameCycle y x) :
    Quotient (Perm.SameCycle.setoid (firstReturnPermutation f keep)) ≃
      Quotient (Perm.SameCycle.setoid f) := by
  let cast : Quotient (Perm.SameCycle.setoid (firstReturnPermutation f keep)) →
      Quotient (Perm.SameCycle.setoid f) :=
    Quotient.map Subtype.val (fun x y => (first_return_same_cycle f keep x y).1)
  have injective : Function.Injective cast := by
    intro left right
    induction left using Quotient.inductionOn with
    | _ x =>
      induction right using Quotient.inductionOn with
      | _ y =>
        intro eq
        exact Quotient.sound ((first_return_same_cycle f keep x y).2 (Quotient.exact eq))
  have onto : Function.Surjective cast := by
    intro face
    induction face using Quotient.inductionOn with
    | _ x =>
      obtain ⟨y, keepY, same⟩ := meets x
      exact ⟨Quotient.mk _ ⟨y, keepY⟩, Quotient.sound same⟩
  exact ofBijective cast ⟨injective, onto⟩

#print axioms firstReturnCycles

end ThrackleEnumeration
