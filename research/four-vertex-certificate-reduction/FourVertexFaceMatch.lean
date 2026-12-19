import CompressedFaceCount
import EulerCountReduction
import FourVertexDartNumbering
import NumberedCertificateRotation
import NumberedFaceTable
import SuppressDart

namespace ThrackleEnumeration

open Equiv

private theorem eraseDups_nodup (xs : List ℕ) : xs.eraseDups.Nodup := by
  have loop (remaining seen : List ℕ) (distinct : seen.Nodup) :
      (List.eraseDupsBy.loop (· == ·) remaining seen).Nodup := by
    induction remaining generalizing seen with
    | nil =>
      rw [List.eraseDupsBy.loop]
      exact List.nodup_reverse.mpr distinct
    | cons a remaining ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih seen distinct
      · rename_i absent
        apply ih
        refine List.nodup_cons.mpr ⟨?_, distinct⟩
        intro member
        have found : seen.any (a == ·) = true :=
          List.any_eq_true.mpr ⟨a, member, by simp⟩
        simp [found] at absent
  exact loop xs [] (by simp)

private theorem numberedVertex_membership (ds : Array ReducedFourVertex.Dart) (v : ℕ) :
    v ∈ (ds.toList.map ReducedFourVertex.Dart.vertex).eraseDups ↔
      ∃ i : Fin ds.size, ds[i.val].vertex = v := by
  simp only [List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨dart, member, label⟩
    obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp member
    rw [Array.getElem_toList] at same
    exact ⟨⟨i, by simpa only [Array.length_toList] using bound⟩,
      (congrArg ReducedFourVertex.Dart.vertex same).trans label⟩
  · rintro ⟨i, label⟩
    refine ⟨ds[i.val], List.mem_iff_getElem.mpr ⟨i.val, ?_, ?_⟩, label⟩
    · simpa only [Array.length_toList] using i.isLt
    · rw [Array.getElem_toList]

/-- The reduced enumeration contains a rotation with the frozen certificate's face count. -/
theorem four_vertex_reduced_face_match {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m) (limit : m ≤ 6)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i) :
    let ds := ReducedFourVertex.darts edges
    let labels := (ds.toList.map ReducedFourVertex.Dart.vertex).eraseDups
    ∃ rows ∈ ReducedFourVertex.rotations ds labels,
      ReducedFourVertex.faceCount ds rows =
        (Finset.univ.image (orbit30 (fun d => r (across30 d)))).card := by
  classical
  dsimp only
  let ds := ReducedFourVertex.darts edges
  let labels := (ds.toList.map ReducedFourVertex.Dart.vertex).eraseDups
  let numbers := fourVertexDartNumbering valid edges length rowsMatch
  let turn := numberedCertificateTurn valid edges length rowsMatch
  let reverse := numbers.permCongrHom (compressedEdgeReversal valid)
  let originalReverse : Perm (Dart30 m) :=
    (show Function.Involutive (@across30 m) from by
      rintro ⟨i, s, b⟩
      cases b <;> rfl).toPerm across30
  let originalFace := originalReverse.trans (certificateRotation valid)
  let compressed := compressedFacePermutation w originalFace
  let face := numbers.permCongrHom compressed
  have uses (v : ℕ) (present : v ∈ labels) : vertexDartNumbers ds v ≠ [] := by
    obtain ⟨i, label⟩ := (numberedVertex_membership ds v).1 present
    have occurs : i.val ∈ vertexDartNumbers ds v :=
      (mem_vertexDartNumbers ds v i.val).2 ⟨i.isLt, by
        rw [getElem!_pos ds i.val i.isLt]
        exact label⟩
    intro absent
    rw [absent] at occurs
    exact List.not_mem_nil occurs
  have covers (i : ℕ) (bound : i < ds.size) : ds[i]!.vertex ∈ labels := by
    apply (numberedVertex_membership ds _).2
    refine ⟨⟨i, bound⟩, ?_⟩
    rw [getElem!_pos ds i bound]
  have localCycles (v : ℕ) (_ : v ∈ labels) :
      turn.IsCycleOn ((vertexDartNumbers ds v).toFinset : Set ℕ) :=
    numberedCertificateTurn_cycles valid edges length limit rowsMatch v
  have alternates (v : ℕ) (_ : v ∈ labels) (i : ℕ) (incident : i ∈ vertexDartNumbers ds v)
      (internal : 4 ≤ v) : ds[i]!.edge ≠ ds[turn i]!.edge := by
    obtain ⟨bound, label⟩ := (mem_vertexDartNumbers ds v i).1 incident
    let d : Fin ds.size := ⟨i, bound⟩
    have turns : turn i = (numberedCertificateRotation valid edges length rowsMatch d).val :=
      numberedCertificateTurn_apply valid edges length rowsMatch d
    have nextInside := (numberedCertificateRotation valid edges length rowsMatch d).isLt
    rw [getElem!_pos ds i bound] at label ⊢
    rw [turns, getElem!_pos ds _ nextInside]
    exact numberedCertificateRotation_alternates valid edges length rowsMatch d (label ▸ internal)
  have reverseStep (d : Fin ds.size) : ReducedFourVertex.reverseDart d.val = (reverse d).val := by
    obtain ⟨original, rfl⟩ := numbers.surjective d
    have exactReversal := fourVertexDartNumbering_reverse valid edges length rowsMatch original
    dsimp only at exactReversal
    change _ = ((numbers.permCongrHom (compressedEdgeReversal valid)) (numbers original)).val
    simpa using exactReversal
  have faceStep (d : Fin ds.size) : (face d).val = turn (reverse d).val := by
    obtain ⟨original, rfl⟩ := numbers.surjective d
    rw [show turn (reverse (numbers original)).val =
      (numberedCertificateRotation valid edges length rowsMatch (reverse (numbers original))).val from
      numberedCertificateTurn_apply valid edges length rowsMatch _]
    have composition := compressed_face_is_reverse_turn valid originalFace (fun _ => rfl) original
    have faceAt : (face (numbers original)).val = (numbers (compressed original)).val := by
      change (numbers (compressed (numbers.symm (numbers original)))).val = _
      rw [Equiv.symm_apply_apply]
    rw [faceAt]
    simpa only [reverse, numberedCertificateRotation, compressed, numbers,
      Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      using congrArg (fun d => (numbers d).val) composition
  obtain ⟨rows, listed, count⟩ := reduced_numbered_face_count ds turn labels
    (eraseDups_nodup _) uses covers localCycles alternates reverse reverseStep face faceStep
  refine ⟨rows, listed, count.trans ?_⟩
  have transported := Nat.card_congr (faceCyclesPermCongr numbers compressed).symm
  exact transported.trans (compressed_face_count valid originalFace (fun _ => rfl))

#print axioms four_vertex_reduced_face_match

private theorem reduced_vertex_count {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m) (limit : m ≤ 6)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i) :
    let labels := ((ReducedFourVertex.darts edges).toList.map ReducedFourVertex.Dart.vertex).eraseDups
    (Finset.univ.image (tail30 w)).card = (usedPrivateLabels w).card + labels.length := by
  classical
  dsimp only
  let ds := ReducedFourVertex.darts edges
  let labels := (ds.toList.map ReducedFourVertex.Dart.vertex).eraseDups
  let numbers := fourVertexDartNumbering valid edges length rowsMatch
  let used := Finset.univ.image (tail30 w)
  let retained := used.filter (fun a => ¬ PrivateLabel w a)
  have readLabel (d : RetainedDart w) :
      ds[(numbers d).val].vertex = normalizedLabel w (tail30 w d.val) :=
    congrArg ReducedFourVertex.Dart.vertex (fourVertexDartNumbering_entry valid edges length rowsMatch d)
  have occurs (a : Label30 4 m) :
      a ∈ retained ↔ ∃ d : RetainedDart w, tail30 w d.val = a := by
    constructor
    · intro present
      obtain ⟨inImage, keep⟩ := Finset.mem_filter.mp present
      obtain ⟨d, _, same⟩ := Finset.mem_image.mp inImage
      exact ⟨⟨d, same ▸ keep⟩, same⟩
    · rintro ⟨d, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨d.val, Finset.mem_univ _, rfl⟩, d.property⟩
  have labelImage : retained.image (normalizedLabel w) = labels.toFinset := by
    ext v
    rw [Finset.mem_image, List.mem_toFinset, numberedVertex_membership]
    constructor
    · rintro ⟨a, present, rfl⟩
      obtain ⟨d, rfl⟩ := (occurs a).1 present
      exact ⟨numbers d, readLabel d⟩
    · rintro ⟨i, entry⟩
      obtain ⟨d, rfl⟩ := numbers.surjective i
      exact ⟨_, (occurs _).2 ⟨d, rfl⟩, (readLabel d).symm.trans entry⟩
  have corresponds (a : Label30 4 m) (present : a ∈ retained) :
      LabelCorresponds w a (normalizedLabel w a) := by
    obtain ⟨d, rfl⟩ := (occurs a).1 present
    exact normalizedLabel_corresponds d.val.1 (tailPosition d.val)
      ((mem_retainedPositions w _ _).2 d.property)
  have labelInj : Set.InjOn (normalizedLabel w) retained := by
    intro a ha b hb same
    exact label_correspondence_injective valid limit (corresponds a ha) (same ▸ corresponds b hb)
  have labelCount : labels.length = retained.card := by
    rw [← List.toFinset_card_of_nodup (eraseDups_nodup _), ← labelImage]
    exact Finset.card_image_of_injOn labelInj
  change used.card = (usedPrivateLabels w).card + labels.length
  rw [labelCount]
  exact (Finset.card_filter_add_card_filter_not (s := used) (PrivateLabel w)).symm

/-- Every valid four-vertex certificate yields an enumerated rotation passing the reduced Euler test. -/
theorem four_vertex_reduced_euler_match {m : ℕ}
    {w : Path30 4 m} {r : Dart30 m → Dart30 m} (valid : valid30 w r = true)
    (edges : List ReducedFourVertex.Edge) (length : edges.length = m) (limit : m ≤ 6)
    (rowsMatch : ∀ (i : Fin m) (h : i.val < edges.length), edges[i.val] = endpointPair w i) :
    let ds := ReducedFourVertex.darts edges
    let labels := (ds.toList.map ReducedFourVertex.Dart.vertex).eraseDups
    ∃ rows ∈ ReducedFourVertex.rotations ds labels,
      labels.length + ReducedFourVertex.faceCount ds rows = ds.size / 2 + 2 := by
  dsimp only
  obtain ⟨rows, listed, faces⟩ := four_vertex_reduced_face_match valid edges length limit rowsMatch
  have vertices := reduced_vertex_count valid edges length limit rowsMatch
  have darts := retained_dart_count valid
  rw [Nat.card_congr (fourVertexDartNumbering valid edges length rowsMatch), Nat.card_fin] at darts
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have euler := valid.2.2.2.2.2.2.2.2
  refine ⟨rows, listed, ?_⟩
  omega

#print axioms four_vertex_reduced_euler_match

end ThrackleEnumeration
