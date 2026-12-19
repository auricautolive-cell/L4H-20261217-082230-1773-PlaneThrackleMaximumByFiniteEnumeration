import Target
import Mathlib.Data.Finset.Card

namespace ThrackleEnumeration

private abbrev startLabel {n m : ℕ} (w : Path30 n m) (i : Fin m) := w i 0

private abbrev endLabel {n m : ℕ} (w : Path30 n m) (i : Fin m) := w i (Fin.last (m + 1))

def EndpointsDisjoint {n m : ℕ} (w : Path30 n m) (i j : Fin m) : Prop :=
  startLabel w i ≠ startLabel w j ∧ startLabel w i ≠ endLabel w j ∧
  endLabel w i ≠ startLabel w j ∧ endLabel w i ≠ endLabel w j

def ShareInternalLabel {n m : ℕ} (w : Path30 n m) (i j : Fin m) : Prop :=
  ∃ u v, w i u = w j v ∧ n ≤ (w i u).val

private theorem common_label {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) {i j : Fin m} (different : i ≠ j) :
    ∃! label, (∃ u, w i u = label) ∧ (∃ v, w j v = label) := by
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  obtain ⟨label, intersection⟩ := Finset.card_eq_one.mp (valid.2.2.2.1 i j different)
  have common (x : Label30 n m) :
      ((∃ u, w i u = x) ∧ (∃ v, w j v = x)) ↔ x = label := by
    simpa only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] using (Iff.of_eq (congrArg (fun s => x ∈ s) intersection))
  exact ⟨label, (common label).2 rfl, fun x => (common x).1⟩

theorem certificate_shared_label_unique {n m : ℕ}
    {w : Path30 n m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    {i j : Fin m} (different : i ≠ j) {l l' : Label30 n m}
    (first : (∃ u, w i u = l) ∧ (∃ v, w j v = l))
    (second : (∃ u, w i u = l') ∧ (∃ v, w j v = l')) :
    l = l' := by
  obtain ⟨_, _, unique⟩ := common_label valid different
  exact (unique l first).trans (unique l' second).symm

/-- The four-vertex enumerator inserts a crossing exactly for a disjoint pair of endpoints. -/
theorem shareInternalLabel_iff_disjoint {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) {i j : Fin m} (different : i ≠ j) :
    ShareInternalLabel w i j ↔ EndpointsDisjoint w i j := by
  obtain ⟨label, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, unique⟩ := common_label valid different
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have boundary := valid.2.1
  constructor
  · rintro ⟨u', v', meet, notVertex⟩
    have noEndpoint (s t : Fin (m + 2)) (endpoint : s = 0 ∨ s = Fin.last (m + 1)) :
        w i s ≠ w j t := by
      intro eq
      have commonVertex := unique (w i s) ⟨⟨s, rfl⟩, ⟨t, eq.symm⟩⟩
      have commonInternal := unique (w i u') ⟨⟨u', rfl⟩, ⟨v', meet.symm⟩⟩
      have isVertex := (boundary i s).2 endpoint
      rw [commonVertex, ← commonInternal] at isVertex
      exact (Nat.not_lt_of_ge notVertex) isVertex
    exact ⟨noEndpoint _ _ (Or.inl rfl), noEndpoint _ _ (Or.inl rfl),
      noEndpoint _ _ (Or.inr rfl), noEndpoint _ _ (Or.inr rfl)⟩
  · intro disjoint
    refine ⟨u, v, hu.trans hv.symm, Nat.le_of_not_gt ?_⟩
    intro isVertex
    have left := (boundary i u).1 isVertex
    have right := (boundary j v).1 (hu.trans hv.symm ▸ isVertex)
    rcases left with rfl | rfl <;> rcases right with rfl | rfl
    · exact disjoint.1 (hu.trans hv.symm)
    · exact disjoint.2.1 (hu.trans hv.symm)
    · exact disjoint.2.2.1 (hu.trans hv.symm)
    · exact disjoint.2.2.2 (hu.trans hv.symm)

/-- The ordered endpoint pairs of a valid certificate distinguish its original edges. -/
theorem certificate_edges_injective {n m : ℕ} {w : Path30 n m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) :
    Function.Injective (fun i => (w i 0, w i (Fin.last (m + 1)))) := by
  intro i j equal
  by_contra different
  obtain ⟨label, _, unique⟩ := common_label valid different
  have sameStart : startLabel w i = startLabel w j := congrArg Prod.fst equal
  have sameEnd : endLabel w i = endLabel w j := congrArg Prod.snd equal
  have startIsCommon := unique (startLabel w i) ⟨⟨0, rfl⟩, ⟨0, sameStart.symm⟩⟩
  have endIsCommon := unique (endLabel w i)
    ⟨⟨Fin.last (m + 1), rfl⟩, ⟨Fin.last (m + 1), sameEnd.symm⟩⟩
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  exact (ne_of_lt (valid.2.2.1 i)) (startIsCommon.trans endIsCommon.symm)

/-- In a valid four-vertex certificate, any edge has at most one crossing partner. -/
theorem unique_crossing_partner_four {m : ℕ} {w : Path30 4 m} {r : Dart30 m → Dart30 m}
    (valid : valid30 w r = true) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k)
    (crossesIJ : ShareInternalLabel w i j) (crossesIK : ShareInternalLabel w i k) :
    j = k := by
  have injective := certificate_edges_injective valid
  have hJ := (shareInternalLabel_iff_disjoint valid hij).1 crossesIJ
  have hK := (shareInternalLabel_iff_disjoint valid hik).1 crossesIK
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have ends (e : Fin m) :
      (startLabel w e).val < 4 ∧ (endLabel w e).val < 4 ∧
      (startLabel w e).val < (endLabel w e).val :=
    ⟨(valid.2.1 e 0).2 (Or.inl rfl),
      (valid.2.1 e (Fin.last (m + 1))).2 (Or.inr rfl), valid.2.2.1 e⟩
  have disjoint (a b : Fin m) (h : EndpointsDisjoint w a b) :
      (startLabel w a).val ≠ (startLabel w b).val ∧
      (startLabel w a).val ≠ (endLabel w b).val ∧
      (endLabel w a).val ≠ (startLabel w b).val ∧
      (endLabel w a).val ≠ (endLabel w b).val := by
    exact ⟨fun eq => h.1 (Fin.ext eq), fun eq => h.2.1 (Fin.ext eq),
      fun eq => h.2.2.1 (Fin.ext eq), fun eq => h.2.2.2 (Fin.ext eq)⟩
  obtain ⟨hi₀, hi₁, hi⟩ := ends i
  obtain ⟨hj₀, hj₁, hj⟩ := ends j
  obtain ⟨hk₀, hk₁, hk⟩ := ends k
  obtain ⟨hij₀₀, hij₀₁, hij₁₀, hij₁₁⟩ := disjoint i j hJ
  obtain ⟨hik₀₀, hik₀₁, hik₁₀, hik₁₁⟩ := disjoint i k hK
  have sameStart : (startLabel w j).val = (startLabel w k).val := by omega
  have sameEnd : (endLabel w j).val = (endLabel w k).val := by omega
  exact injective (Prod.ext (Fin.ext sameStart) (Fin.ext sameEnd))

/-- All shared internal positions on any one path of a four-vertex certificate coincide. -/
theorem unique_shared_internal_position_four {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    {i j k : Fin m} {u u' v v' : Fin (m + 2)}
    (hij : i ≠ j) (hik : i ≠ k)
    (first : w i u = w j v) (second : w i u' = w k v')
    (internal : 4 ≤ (w i u).val) (internal' : 4 ≤ (w i u').val) :
    u = u' := by
  have partners := unique_crossing_partner_four valid hij hik
    ⟨u, v, first, internal⟩ ⟨u', v', second, internal'⟩
  subst k
  obtain ⟨label, _, unique⟩ := common_label valid hij
  have labelFirst := unique (w i u) ⟨⟨u, rfl⟩, ⟨v, first.symm⟩⟩
  have labelSecond := unique (w i u') ⟨⟨u', rfl⟩, ⟨v', second.symm⟩⟩
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  exact valid.1 i u u' (labelFirst.trans labelSecond.symm)

#print axioms shareInternalLabel_iff_disjoint
#print axioms unique_crossing_partner_four
#print axioms unique_shared_internal_position_four

end ThrackleEnumeration
