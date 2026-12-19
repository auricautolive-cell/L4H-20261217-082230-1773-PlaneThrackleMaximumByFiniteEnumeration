import RetainedPathPositions

namespace ThrackleEnumeration

/-- The endpoint at which an original dart starts. -/
def tailPosition {m : ℕ} (d : Dart30 m) : Fin (m + 2) :=
  if d.2.2 then d.2.1.succ else d.2.1.castSucc

def RetainedDart {n m : ℕ} (w : Path30 n m) :=
  {d : Dart30 m // ¬ PrivateLabel w (tail30 w d)}

/-- A retained position and one of the two directions along its original edge.
At an endpoint only the direction into the edge is available. -/
structure RetainedDirection {n m : ℕ} (w : Path30 n m) where
  edge : Fin m
  position : Fin (m + 2)
  backwards : Bool
  retained : position ∈ retainedPositions w edge
  stepsIntoEdge : if backwards then 0 < position.val else position.val < m + 1

private def dartDirection {n m : ℕ} {w : Path30 n m} (d : RetainedDart w) :
    RetainedDirection w where
  edge := d.val.1
  position := tailPosition d.val
  backwards := d.val.2.2
  retained := (mem_retainedPositions w _ _).2 d.property
  stepsIntoEdge := by
    obtain ⟨d, _⟩ := d
    obtain ⟨i, s, b⟩ := d
    cases b
    · exact s.isLt
    · exact Nat.succ_pos s.val

private def directionDart {n m : ℕ} {w : Path30 n m} (q : RetainedDirection w) :
    RetainedDart w := by
  obtain ⟨i, u, b, retained, steps⟩ := q
  cases b
  · let segment : Fin (m + 1) := ⟨u.val, steps⟩
    refine ⟨(i, segment, false), ?_⟩
    have position : segment.castSucc = u := Fin.ext rfl
    change ¬ PrivateLabel w (w i segment.castSucc)
    rw [position]
    exact (mem_retainedPositions w i u).1 retained
  · let segment : Fin (m + 1) := ⟨u.val - 1, by have bound := u.isLt; omega⟩
    refine ⟨(i, segment, true), ?_⟩
    have position : segment.succ = u := by
      apply Fin.ext
      change u.val - 1 + 1 = u.val
      change 0 < u.val at steps
      omega
    change ¬ PrivateLabel w (w i segment.succ)
    rw [position]
    exact (mem_retainedPositions w i u).1 retained

/-- A retained dart is exactly a direction at a retained position on a fixed edge. -/
def retainedDartDirection {n m : ℕ} (w : Path30 n m) :
    RetainedDart w ≃ RetainedDirection w where
  toFun := dartDirection
  invFun := directionDart
  left_inv := by
    rintro ⟨⟨i, s, b⟩, retained⟩
    cases b
    · rfl
    · apply Subtype.ext
      change (i, (⟨s.val + 1 - 1, _⟩ : Fin (m + 1)), true) = (i, s, true)
      exact Prod.ext rfl (Prod.ext (Fin.ext (Nat.add_sub_cancel _ _)) rfl)
  right_inv := by
    rintro ⟨i, u, b, retained, steps⟩
    cases b
    · rfl
    · have corrected : (⟨u.val - 1 + 1, by
          have bound := u.isLt
          omega⟩ : Fin (m + 2)) = u := by
        apply Fin.ext
        change 0 < u.val at steps
        change u.val - 1 + 1 = u.val
        omega
      unfold dartDirection
      change RetainedDirection.mk i ⟨u.val - 1 + 1, _⟩ true _ _ =
        RetainedDirection.mk i u true retained steps
      simp only [corrected]

theorem retainedDartDirection_edge {n m : ℕ} {w : Path30 n m} (d : RetainedDart w) :
    (retainedDartDirection w d).edge = d.val.1 := rfl

theorem retainedDartDirection_backwards {n m : ℕ} {w : Path30 n m} (d : RetainedDart w) :
    (retainedDartDirection w d).backwards = d.val.2.2 := rfl

theorem retainedDartDirection_tail {n m : ℕ} {w : Path30 n m} (d : RetainedDart w) :
    w (retainedDartDirection w d).edge (retainedDartDirection w d).position = tail30 w d.val := rfl

#print axioms retainedDartDirection

end ThrackleEnumeration
