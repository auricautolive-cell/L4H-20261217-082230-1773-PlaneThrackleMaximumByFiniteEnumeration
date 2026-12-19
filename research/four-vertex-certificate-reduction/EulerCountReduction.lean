import RetainedDartPosition
import Mathlib.Data.Fintype.Card

namespace ThrackleEnumeration

/-- Private labels appearing in the certificate, counted once per vertex. -/
noncomputable def usedPrivateLabels {n m : ℕ} (w : Path30 n m) : Finset (Label30 n m) := by
  classical
  exact (Finset.univ.image (tail30 w)).filter (PrivateLabel w)

/-- An interior private label has exactly two darts, one in each direction on its path. -/
private noncomputable def privateDartEquiv {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) :
    {d : Dart30 m // PrivateLabel w (tail30 w d)} ≃ (usedPrivateLabels w) × Bool := by
  classical
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  let number (d : {d : Dart30 m // PrivateLabel w (tail30 w d)}) :
      (usedPrivateLabels w) × Bool :=
    (⟨tail30 w d.val, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨d.val, Finset.mem_univ _, rfl⟩, d.property⟩⟩, d.val.2.2)
  apply Equiv.ofBijective number
  constructor
  · rintro ⟨⟨i, s, b⟩, privateLabel⟩ ⟨⟨j, t, c⟩, _⟩ same
    have label : tail30 w (i, s, b) = tail30 w (j, t, c) :=
      congrArg (fun q : (usedPrivateLabels w) × Bool => q.1.val) same
    have direction : b = c := congrArg Prod.snd same
    have edge : i = j := privateLabel.2 i j (tailPosition (i, s, b))
      (tailPosition (j, t, c)) rfl label.symm
    subst j
    subst c
    have position := valid.1 i _ _ label
    have value := congrArg (fun u : Fin (m + 2) => u.val) position
    have segment : s = t := by
      cases b
      · exact Fin.ext value
      · exact Fin.ext (Nat.add_right_cancel value)
    subst t
    rfl
  · rintro ⟨⟨label, used⟩, b⟩
    obtain ⟨occurs, privateLabel⟩ := Finset.mem_filter.mp used
    obtain ⟨d, _, tail⟩ := Finset.mem_image.mp occurs
    let u := tailPosition d
    have atPosition : w d.1 u = label := tail
    have interior (endpoint : u = 0 ∨ u = Fin.last (m + 1)) : False := by
      have vertex := (valid.2.1 d.1 u).2 endpoint
      rw [atPosition] at vertex
      exact (Nat.not_lt_of_ge privateLabel.1) vertex
    have beforeEnd : u.val < m + 1 := by
      have bound := u.isLt
      by_contra! tooFar
      exact interior (Or.inr (Fin.ext (by simp only [Fin.val_last]; omega)))
    have afterStart : 0 < u.val := by
      by_contra! tooEarly
      exact interior (Or.inl (Fin.ext (by simp only [Fin.val_zero]; omega)))
    have lifts (s : Fin (m + 1)) (atTail : tailPosition (d.1, s, b) = u) :
        ∃ x, number x = (⟨label, used⟩, b) := by
      have tailLabel : tail30 w (d.1, s, b) = label :=
        (congrArg (w d.1) atTail).trans atPosition
      refine ⟨⟨(d.1, s, b), tailLabel ▸ privateLabel⟩, ?_⟩
      exact Prod.ext (Subtype.ext tailLabel) rfl
    cases b
    · exact lifts ⟨u.val, beforeEnd⟩ (Fin.ext rfl)
    · exact lifts ⟨u.val - 1, by omega⟩ (Fin.ext (by
        change u.val - 1 + 1 = u.val
        omega))

/-- Each suppressed private vertex removes one unoriented segment. -/
theorem retained_dart_count {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true) :
    Nat.card (RetainedDart w) + 2 * (usedPrivateLabels w).card = 2 * (m * (m + 1)) := by
  classical
  unfold RetainedDart
  let privateDart (d : Dart30 m) := PrivateLabel w (tail30 w d)
  have partition := Fintype.card_subtype_compl privateDart
  have removed := Fintype.card_congr (privateDartEquiv valid)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at removed
  have total : Fintype.card (Dart30 m) = 2 * (m * (m + 1)) := by
    simp [Nat.mul_comm 2, Nat.mul_assoc]
  rw [Nat.card_eq_fintype_card, partition, total, removed]
  have enough : Fintype.card {d : Dart30 m // PrivateLabel w (tail30 w d)} ≤
      Fintype.card (Dart30 m) := Fintype.card_le_of_injective _ Subtype.val_injective
  rw [removed, total] at enough
  omega

#print axioms retained_dart_count

end ThrackleEnumeration
