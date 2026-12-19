import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.List.FinRange

namespace ThrackleEnumeration

open Equiv

/-- A cycle through the members of a nodup list can be written as the successor pairs of a list
beginning with the distinguished element. -/
theorem cycle_order_from_first {D : Type*} [DecidableEq D] (turn : Perm D)
    (first : D) (rest : List D) (distinct : (first :: rest).Nodup)
    (cycle : turn.IsCycleOn ((first :: rest).toFinset : Set D)) :
    ∃ order : List D, order.Perm rest ∧
      ∀ pair ∈ ((first :: order).zip (order ++ [first])), turn pair.1 = pair.2 := by
  let members := (first :: rest).toFinset
  have size : members.card = rest.length + 1 := List.toFinset_card_of_nodup distinct
  have startMem : first ∈ members := List.mem_toFinset.mpr (by simp)
  have stepped (k : ℕ) : (turn ^ k) first ∈ members := by
    induction k with
    | zero => simpa using startMem
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact cycle.1.mapsTo ih
  have compare {a b : ℕ} (ha : a < members.card) (hb : b < members.card)
      (eq : (turn ^ a) first = (turn ^ b) first) : a = b :=
    cycle.injOn_pow_apply startMem ha hb eq
  let order := List.ofFn (fun i : Fin rest.length => (turn ^ (i.val + 1)) first)
  have orderSize : order.length = rest.length := List.length_ofFn
  have nodup : order.Nodup := by
    apply List.nodup_ofFn.mpr
    intro a b eq
    have aLt : a.val + 1 < members.card := by
      rw [size]
      exact Nat.succ_lt_succ a.isLt
    have bLt : b.val + 1 < members.card := by
      rw [size]
      exact Nat.succ_lt_succ b.isLt
    exact Fin.ext (Nat.succ.inj (compare aLt bLt eq))
  have lower {i : ℕ} (hi : i < order.length) : order[i] = (turn ^ (i + 1)) first := by
    simp [order]
  have sameMembers (x : D) : x ∈ order ↔ x ∈ rest := by
    constructor
    · intro h
      obtain ⟨i, bounded, row⟩ := List.mem_iff_getElem.mp h
      have inMembers := stepped (i + 1)
      rw [← lower bounded, row] at inMembers
      have hMem : x ∈ first :: rest := List.mem_toFinset.mp inMembers
      rcases List.mem_cons.mp hMem with fixed | has
      · have iLt : i + 1 < members.card := by omega
        have zLt : 0 < members.card := by omega
        have eq : (turn ^ (i + 1)) first = (turn ^ (0 : ℕ)) first := by
          simpa using (lower bounded).symm.trans (row.trans fixed)
        have impossible := compare iLt zLt eq
        omega
      · exact has
    · intro h
      have has : x ∈ members := List.mem_toFinset.mpr (List.mem_cons_of_mem first h)
      obtain ⟨k, bound, reached⟩ := cycle.exists_pow_eq startMem has
      cases k with
      | zero =>
        have eq : first = x := by simpa using reached
        exact (distinct.notMem (eq.symm ▸ h)).elim
      | succ k =>
        change k + 1 < members.card at bound
        have within : k < order.length := by omega
        exact List.mem_iff_getElem.mpr ⟨k, within, (lower within).trans reached⟩
  refine ⟨order, (List.perm_ext_iff_of_nodup nodup distinct.of_cons).2 sameMembers, ?_⟩
  intro pair membership
  obtain ⟨i, bounded, index⟩ := List.mem_iff_getElem.mp membership
  have iLt : i < order.length + 1 := by simpa using bounded
  have rightLt : i < (order ++ [first]).length := by simpa using iLt
  have left (j : ℕ) (hj : j < (first :: order).length) :
      (first :: order)[j] = (turn ^ j) first := by
    cases j with
    | zero => simp
    | succ j => exact lower (Nat.lt_of_succ_lt_succ hj)
  rw [← index, List.getElem_zip]
  change turn (first :: order)[i] = (order ++ [first])[i]
  rw [left i, ← Perm.mul_apply, ← pow_succ']
  by_cases earlier : i < order.length
  · rw [List.getElem_append_left earlier, lower earlier]
  · have last : order.length ≤ i := Nat.le_of_not_gt earlier
    rw [List.getElem_append_right last]
    have final : i = order.length := by omega
    have period : i + 1 = members.card := by omega
    rw [period, cycle.pow_card_apply startMem]
    simp [final]

#print axioms cycle_order_from_first

end ThrackleEnumeration
