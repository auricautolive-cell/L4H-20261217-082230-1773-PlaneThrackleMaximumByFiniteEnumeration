import ReducedFourVertex
import Mathlib.Data.Nat.Bitwise
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.List.FinRange

namespace ThrackleEnumeration

open Equiv

private def ClosedExcept (next : ℕ → ℕ) (visited dart : ℕ) : Prop :=
  ∀ i, visited.testBit i = true → visited.testBit (next i) = true ∨ next i = dart

private theorem add_mark (visited dart i : ℕ) :
    (visited ||| (1 <<< dart)).testBit i = true ↔ visited.testBit i = true ∨ i = dart := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rw [Bool.or_eq_true, decide_eq_true_eq]
  exact or_congr Iff.rfl eq_comm

private theorem next_closed (next : ℕ → ℕ) (visited dart : ℕ)
    (closure : ClosedExcept next visited dart) :
    ClosedExcept next (visited ||| (1 <<< dart)) (next dart) := by
  intro i seen
  rcases (add_mark visited dart i).1 seen with old | rfl
  · exact Or.inl ((add_mark visited dart (next i)).2 (closure i old))
  · exact Or.inr rfl

/-- The old marks and the bounded traversal describe exactly the bits set by `markFace`.
The closure hypothesis allows only the current dart to be missing as a successor. -/
theorem reduced_mark_face_bits (next : ℕ → ℕ) (fuel dart visited query : ℕ)
    (closure : ClosedExcept next visited dart) :
    (ReducedFourVertex.markFace next fuel dart visited).testBit query = true ↔
      visited.testBit query = true ∨ ∃ t < fuel, (next^[t]) dart = query := by
  induction fuel generalizing dart visited with
  | zero => simp [ReducedFourVertex.markFace]
  | succ fuel ih =>
    cases current : visited.testBit dart with
    | true =>
      have allMarked (t : ℕ) : visited.testBit ((next^[t]) dart) = true := by
        induction t with
        | zero => exact current
        | succ t previous =>
          rw [Function.iterate_succ_apply']
          rcases closure _ previous with seen | returns
          · exact seen
          · simpa only [returns] using current
      simp only [ReducedFourVertex.markFace, current, ite_true]
      constructor
      · exact Or.inl
      · rintro (old | ⟨t, _, reached⟩)
        · exact old
        · exact reached ▸ allMarked t
    | false =>
      simp only [ReducedFourVertex.markFace, current, Bool.false_eq_true, ite_false]
      rw [ih (next dart) (visited ||| (1 <<< dart)) (next_closed next visited dart closure)]
      rw [add_mark]
      constructor
      · rintro ((old | rfl) | ⟨t, ht, reached⟩)
        · exact Or.inl old
        · exact Or.inr ⟨0, Nat.succ_pos fuel, rfl⟩
        · exact Or.inr ⟨t + 1, Nat.succ_lt_succ ht,
            (Function.iterate_succ_apply next t dart).trans reached⟩
      · rintro (old | ⟨t, ht, reached⟩)
        · exact Or.inl (Or.inl old)
        · cases t with
          | zero => exact Or.inl (Or.inr reached.symm)
          | succ t =>
            rw [Function.iterate_succ_apply] at reached
            exact Or.inr ⟨t, Nat.lt_of_succ_lt_succ ht, reached⟩

#print axioms reduced_mark_face_bits

private theorem bounded_face_cycle {size : ℕ} (face : Perm (Fin size))
    (start query : Fin size) :
    face.SameCycle start query ↔ ∃ k < size, (face ^ k) start = query := by
  classical
  constructor
  · intro same
    by_cases fixed : face start = start
    · exact ⟨0, Nat.zero_lt_of_lt start.isLt, by simpa using same.eq_of_left fixed⟩
    · obtain ⟨k, within, eq⟩ := same.exists_pow_eq_of_mem_support (Perm.mem_support.mpr fixed)
      have bound : (face.cycleOf start).support.card ≤ size := by
        simpa using Finset.card_le_univ (s := (face.cycleOf start).support)
      exact ⟨k, within.trans_le bound, eq⟩
  · rintro ⟨k, _, rfl⟩
    exact Perm.sameCycle_pow_right.mpr Perm.SameCycle.rfl

private theorem numbered_walk {size : ℕ} (face : Perm (Fin size)) (next : ℕ → ℕ)
    (step : ∀ d : Fin size, next d.val = (face d).val) (start : Fin size) (k : ℕ) :
    (next^[k]) start.val = ((face ^ k) start).val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', pow_succ', Perm.mul_apply, ih, step]

/-- At the enumerator's full fuel, marking visits one entire face cycle. -/
theorem reduced_mark_face_cycle {size : ℕ} (face : Perm (Fin size))
    (next : ℕ → ℕ) (step : ∀ d : Fin size, next d.val = (face d).val)
    (visited : ℕ) (start query : Fin size) (closure : ClosedExcept next visited start.val) :
    (ReducedFourVertex.markFace next size start.val visited).testBit query.val = true ↔
      visited.testBit query.val = true ∨ face.SameCycle start query := by
  rw [reduced_mark_face_bits next size start.val visited query.val closure,
    bounded_face_cycle face start query]
  simp only [numbered_walk face next step start, Fin.val_inj]

#print axioms reduced_mark_face_cycle

private theorem fin_range_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.range_succ]
    change (List.finRange n).map Fin.val ++ [n] = _
    rw [ih]

/-- The reduced enumerator counts the cycles of any numbered permutation it traverses. -/
theorem reduced_face_count {ds : Array ReducedFourVertex.Dart} (rotation : ReducedFourVertex.Rotation)
    (face : Perm (Fin ds.size))
    (step : ∀ d : Fin ds.size,
      ReducedFourVertex.nextFace
        (rotation.foldl (fun table (i, j) => table.set! i j) (Array.replicate ds.size 0))
        d.val = (face d).val) :
    ReducedFourVertex.faceCount ds rotation = Nat.card (Quotient (Perm.SameCycle.setoid face)) := by
  classical
  let n := ds.size
  let Cycle := Quotient (Perm.SameCycle.setoid face)
  let _ : Fintype Cycle := Fintype.ofFinite Cycle
  let toCycle (d : Fin n) : Cycle := Quotient.mk _ d
  let next := ReducedFourVertex.nextFace
    (rotation.foldl (fun table (i, j) => table.set! i j) (Array.replicate n 0))
  let visit (state : ℕ × ℕ) (dart : ℕ) : ℕ × ℕ :=
    if state.1.testBit dart then state
    else (ReducedFourVertex.markFace next n dart state.1, state.2 + 1)
  have cycleEq (a b : Fin n) : toCycle a = toCycle b ↔ face.SameCycle a b :=
    Quotient.eq_iff_equiv
  have changing (queue : List (Fin n)) (state : ℕ × ℕ) (seen : Finset Cycle)
      (count : state.2 = seen.card)
      (bounded : ∀ i : ℕ, state.1.testBit i = true → i < n)
      (marks : ∀ i : Fin n, state.1.testBit i.val = true ↔ toCycle i ∈ seen) :
      ((queue.map Fin.val).foldl visit state).2 = (seen ∪ (queue.toFinset.image toCycle)).card := by
    induction queue generalizing state seen with
    | nil => simpa using count
    | cons first queue ih =>
      simp only [List.map_cons, List.foldl_cons, List.toFinset_cons, Finset.image_insert]
      by_cases marked : state.1.testBit first.val = true
      · have hit := (marks first).1 marked
        rw [show visit state first.val = state by simp [visit, marked]]
        rw [ih state seen count bounded marks]
        congr 1
        ext c
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (old | rest)
          · exact Or.inl old
          · exact Or.inr (Or.inr rest)
        · rintro (old | rfl | rest)
          · exact Or.inl old
          · exact Or.inl hit
          · exact Or.inr rest
      · have fresh : toCycle first ∉ seen := fun h => marked ((marks first).2 h)
        have closure : ClosedExcept next state.1 first.val := by
          intro i h
          let d : Fin n := ⟨i, bounded i h⟩
          have same : toCycle (face d) = toCycle d :=
            ((cycleEq d (face d)).2
              (Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl)).symm
          have active := (marks d).1 h
          have inSeen : toCycle (face d) ∈ seen := same.symm ▸ active
          have numbered : next i = (face d).val := step d
          rw [numbered]
          exact Or.inl ((marks (face d)).2 inSeen)
        let updated := ReducedFourVertex.markFace next n first.val state.1
        have nextBounded (i : ℕ) (h : updated.testBit i = true) : i < n := by
          rcases (reduced_mark_face_bits next n first.val state.1 i closure).1 h with old | ⟨k, _, hit⟩
          · exact bounded i old
          · rw [← hit, numbered_walk face next step first k]
            exact ((face ^ k) first).isLt
        have nextMarks (d : Fin n) : updated.testBit d.val = true ↔
            toCycle d ∈ insert (toCycle first) seen := by
          rw [reduced_mark_face_cycle face next step state.1 first d closure, marks d, Finset.mem_insert,
            ← cycleEq first d, eq_comm (a := toCycle first)]
          exact or_comm
        have increment : state.2 + 1 = (insert (toCycle first) seen).card := by
          rw [Finset.card_insert_of_notMem fresh, count]
        rw [show visit state first.val = (updated, state.2 + 1) by simp [visit, marked, updated]]
        rw [ih (updated, state.2 + 1) (insert (toCycle first) seen) increment nextBounded nextMarks]
        congr 1
        ext c
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
  have every : ((List.finRange n).toFinset.image toCycle) = (Finset.univ : Finset Cycle) := by
    apply Finset.eq_univ_of_forall
    intro c
    induction c using Quotient.inductionOn with
    | _ d =>
      exact Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr (List.mem_finRange d), rfl⟩
  have counts := changing (List.finRange n) (0, 0) ∅ (by simp)
    (by simp) (by simp)
  rw [fin_range_values, every, Finset.empty_union, Finset.card_univ] at counts
  rw [Nat.card_eq_fintype_card]
  exact counts

#print axioms reduced_face_count

end ThrackleEnumeration
