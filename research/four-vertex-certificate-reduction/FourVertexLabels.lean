import RetainedPathPositions
import FourVertexEdgeList

namespace ThrackleEnumeration

private def crossingCode {m : ℕ} (i j : Fin m) : ℕ :=
  4 + 6 * min i.val j.val + max i.val j.val

/-- Original vertices retain their numbers. An internal crossing uses the number
assigned by the reduced enumerator to the two original edges that share it. -/
def LabelCorresponds {m : ℕ} (w : Path30 4 m) (label : Label30 4 m)
    (number : ℕ) : Prop :=
  (label.val < 4 ∧ number = label.val) ∨
    (4 ≤ label.val ∧ ∃ i j : Fin m, i ≠ j ∧
      (∃ u, w i u = label) ∧ (∃ v, w j v = label) ∧ number = crossingCode i j)

private theorem crossingCode_comm {m : ℕ} (i j : Fin m) : crossingCode i j = crossingCode j i := by
  simp only [crossingCode, min_comm i.val j.val, max_comm i.val j.val]

private theorem same_crossingCode {m : ℕ} (limit : m ≤ 6) (i j k l : Fin m)
    (same : crossingCode i j = crossingCode k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have ordered {a b c d : Fin m} (first : a.val ≤ b.val) (second : c.val ≤ d.val)
      (code : crossingCode a b = crossingCode c d) : a = c ∧ b = d := by
    have bLt := b.isLt
    have dLt := d.isLt
    simp only [crossingCode, min_eq_left first, max_eq_right first,
      min_eq_left second, max_eq_right second] at code
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rcases le_total i.val j.val with first | first <;> rcases le_total k.val l.val with second | second
  · exact Or.inl (ordered first second same)
  · exact Or.inr (ordered first second (same.trans (crossingCode_comm k l)))
  · obtain ⟨jl, il⟩ := ordered first second ((crossingCode_comm j i).trans same)
    exact Or.inr ⟨il, jl⟩
  · obtain ⟨jl, ik⟩ := ordered first second
      ((crossingCode_comm j i).trans (same.trans (crossingCode_comm k l)))
    exact Or.inl ⟨ik, jl⟩

private theorem third_row_excluded {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    {label : Label30 4 m} (internal : 4 ≤ label.val)
    {i j k : Fin m} (different : i ≠ j)
    (first : ∃ u, w i u = label) (second : ∃ v, w j v = label)
    (third : ∃ t, w k t = label) : k = i ∨ k = j := by
  by_contra! outside
  obtain ⟨u, hu⟩ := first
  obtain ⟨v, hv⟩ := second
  obtain ⟨t, ht⟩ := third
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have vertex := valid.2.2.2.2.1 i j k u v t different
    (Ne.symm outside.1) (Ne.symm outside.2) (hu.trans hv.symm) (hu.trans ht.symm)
  rw [hu] at vertex
  exact (Nat.not_lt_of_ge internal) vertex

theorem retained_label_corresponds {m : ℕ} (w : Path30 4 m)
    (i : Fin m) (u : Fin (m + 2)) (retained : u ∈ retainedPositions w i) :
    ∃ number, LabelCorresponds w (w i u) number := by
  by_cases vertex : (w i u).val < 4
  · exact ⟨_, Or.inl ⟨vertex, rfl⟩⟩
  · have internal := Nat.le_of_not_gt vertex
    obtain ⟨j, v, different, shared⟩ := (retained_internal_iff_shared w i u internal).1 retained
    exact ⟨_, Or.inr ⟨internal, i, j, different, ⟨u, rfl⟩, ⟨v, shared.symm⟩, rfl⟩⟩

theorem label_correspondence_functional {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    {label : Label30 4 m} {a b : ℕ}
    (first : LabelCorresponds w label a) (second : LabelCorresponds w label b) : a = b := by
  rcases first with ⟨vertex, rfl⟩ | ⟨internal, i, j, different, leftRow, rightRow, rfl⟩
  · rcases second with ⟨_, rfl⟩ | ⟨internal, _⟩
    · rfl
    · exact ((Nat.not_lt_of_ge internal) vertex).elim
  · rcases second with ⟨vertex, _⟩ | ⟨_, k, l, distinct, thirdRow, fourthRow, rfl⟩
    · exact ((Nat.not_lt_of_ge internal) vertex).elim
    · rcases third_row_excluded valid internal different leftRow rightRow thirdRow with rfl | rfl
      · rcases third_row_excluded valid internal different leftRow rightRow fourthRow with rfl | rfl
        · exact (distinct rfl).elim
        · rfl
      · rcases third_row_excluded valid internal different leftRow rightRow fourthRow with rfl | rfl
        · exact crossingCode_comm _ _
        · exact (distinct rfl).elim

theorem label_correspondence_injective {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) (limit : m ≤ 6)
    {left right : Label30 4 m} {number : ℕ}
    (first : LabelCorresponds w left number) (second : LabelCorresponds w right number) :
    left = right := by
  have codeBound (i j : Fin m) : 4 ≤ crossingCode i j := by unfold crossingCode; omega
  rcases first with ⟨vertex, rfl⟩ | ⟨_, i, j, different, leftI, leftJ, rfl⟩
  · rcases second with ⟨_, same⟩ | ⟨_, k, l, _, _, _, same⟩
    · exact Fin.ext same
    · exact ((Nat.not_lt_of_ge (codeBound k l)) (same ▸ vertex)).elim
  · rcases second with ⟨vertex, same⟩ | ⟨_, k, l, _, rightK, rightL, same⟩
    · exact ((Nat.not_lt_of_ge (codeBound i j)) (same.symm ▸ vertex)).elim
    · rcases same_crossingCode limit i j k l same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact certificate_shared_label_unique valid different ⟨leftI, leftJ⟩ ⟨rightK, rightL⟩
      · exact certificate_shared_label_unique valid different ⟨leftI, leftJ⟩ ⟨rightL, rightK⟩

#print axioms retained_label_corresponds
#print axioms label_correspondence_functional
#print axioms label_correspondence_injective

end ThrackleEnumeration
