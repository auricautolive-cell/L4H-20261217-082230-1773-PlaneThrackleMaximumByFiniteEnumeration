import Mathlib.Logic.Equiv.Fin.Basic

namespace ThrackleEnumeration

open Equiv

private def rowIndexSplit {A : Type*} (head : List A) (tail : List (List A)) :
    (Σ row : Fin (head :: tail).length, Fin ((head :: tail).get row).length) ≃
      Fin head.length ⊕ (Σ row : Fin tail.length, Fin (tail.get row).length) where
  toFun x := Fin.cases
    (motive := fun row => Fin ((head :: tail).get row).length → _)
    (fun j => Sum.inl j) (fun i j => Sum.inr ⟨i, j⟩) x.1 x.2
  invFun
    | .inl j => ⟨0, j⟩
    | .inr ⟨i, j⟩ => ⟨i.succ, j⟩
  left_inv := by
    rintro ⟨i, j⟩
    induction i using Fin.cases <;> rfl
  right_inv := by
    rintro (j | ⟨i, j⟩)
    · rfl
    · rfl

/-- Row indices followed by within-row indices enumerate the flattened list in order. -/
def flattenedListIndex {A : Type*} :
    (rows : List (List A)) → (Σ row : Fin rows.length, Fin (rows.get row).length) ≃
      Fin rows.flatten.length
  | [] => ⟨fun x => x.1.elim0, fun x => x.elim0, fun x => x.1.elim0, fun x => x.elim0⟩
  | head :: tail =>
      (rowIndexSplit head tail).trans
        ((Equiv.sumCongr (Equiv.refl _) (flattenedListIndex tail)).trans
          (finSumFinEquiv.trans (finCongr (by simp))))

theorem flattenedListIndex_get {A : Type*} (rows : List (List A))
    (row : Fin rows.length) (column : Fin (rows.get row).length) :
    rows.flatten.get (flattenedListIndex rows ⟨row, column⟩) = (rows.get row).get column := by
  induction rows with
  | nil => exact row.elim0
  | cons head tail ih =>
    refine Fin.cases (motive := fun i => ∀ j : Fin ((head :: tail).get i).length,
      (head :: tail).flatten.get (flattenedListIndex (head :: tail) ⟨i, j⟩) =
        ((head :: tail).get i).get j) ?_ ?_ row column
    · intro j
      change Fin head.length at j
      have bound : j.val < (head ++ tail.flatten).length := by
        have inside : j.val < head.length := j.isLt
        rw [List.length_append]
        omega
      change (head ++ tail.flatten)[j.val]'bound = head.get j
      rw [List.getElem_append_left j.isLt]
      rfl
    · intro i j
      let k := flattenedListIndex tail ⟨i, j⟩
      have bound : head.length + k.val < (head ++ tail.flatten).length := by
        rw [List.length_append]
        exact Nat.add_lt_add_left k.isLt _
      change (head ++ tail.flatten)[head.length + k.val]'bound =
        (tail.get i).get j
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      have same := ih i j
      change tail.flatten[k.val] = (tail.get i).get j at same
      simpa only [Nat.add_sub_cancel_left] using same

#print axioms flattenedListIndex_get

end ThrackleEnumeration
