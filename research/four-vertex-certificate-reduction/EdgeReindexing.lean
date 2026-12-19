import Target
import Mathlib.Data.Finset.Card

namespace ThrackleEnumeration

private theorem orbit_conjugate {m : ℕ} (e : Dart30 m ≃ Dart30 m)
    (f g : Dart30 m → Dart30 m) (commutes : ∀ d, e (g d) = f (e d))
    (d : Dart30 m) : (orbit30 g d).map e.toEmbedding = orbit30 f (e d) := by
  have iterate (k : ℕ) : e ((g^[k]) d) = (f^[k]) (e d) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', commutes, ih]
  unfold orbit30
  rw [Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro k _
  exact iterate k

private theorem orbit_mem_conjugate {m : ℕ} (e : Dart30 m ≃ Dart30 m)
    (f g : Dart30 m → Dart30 m) (commutes : ∀ d, e (g d) = f (e d))
    (d x : Dart30 m) : x ∈ orbit30 g d ↔ e x ∈ orbit30 f (e d) := by
  rw [← orbit_conjugate e f g commutes]
  change x ∈ orbit30 g d ↔ e.toEmbedding x ∈ (orbit30 g d).map e.toEmbedding
  exact (Finset.mem_map' e.toEmbedding).symm

private theorem orbit_count_conjugate {m : ℕ} (e : Dart30 m ≃ Dart30 m)
    (f g : Dart30 m → Dart30 m) (commutes : ∀ d, e (g d) = f (e d)) :
    (Finset.univ.image (orbit30 g)).card = (Finset.univ.image (orbit30 f)).card := by
  let transport := Finset.map e.toEmbedding
  have mapped : (Finset.univ.image (orbit30 g)).image transport =
      Finset.univ.image (orbit30 f) := by
    rw [Finset.image_image]
    ext face
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    simp only [transport, orbit_conjugate e f g commutes]
    exact (e.surjective.exists (p := fun x => orbit30 f x = face)).symm
  rw [← mapped, Finset.card_image_of_injective _ (Finset.map_injective _)]

/-- Reorder the original edges while preserving their orientations and path positions. -/
theorem valid_reindex_edges {n m : ℕ} (w : Path30 n m) (r : Dart30 m → Dart30 m)
    (index : Fin m ≃ Fin m) (valid : valid30 w r = true) :
    let darts := index.prodCongr (Equiv.refl (Fin (m + 1) × Bool))
    valid30 (fun i => w (index i)) (fun d => darts.symm (r (darts d))) = true := by
  dsimp only
  let darts := index.prodCongr (Equiv.refl (Fin (m + 1) × Bool))
  let paths : Path30 n m := fun i => w (index i)
  let rotation : Dart30 m → Dart30 m := fun d => darts.symm (r (darts d))
  change valid30 paths rotation = true
  have rotates (d : Dart30 m) : darts (rotation d) = r (darts d) :=
    darts.apply_symm_apply _
  have reverses (d : Dart30 m) : darts (across30 d) = across30 (darts d) := rfl
  have tails (d : Dart30 m) : tail30 paths d = tail30 w (darts d) := rfl
  have edge (d : Dart30 m) : (darts d).1 = index d.1 := rfl
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid ⊢
  obtain ⟨hinj, hbound, hord, hpairs, htriples, hrot, horbit, halt, heuler⟩ := valid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u v h
    exact hinj (index i) u v h
  · intro i u
    exact hbound (index i) u
  · intro i
    exact hord (index i)
  · intro i j different
    exact hpairs (index i) (index j) (fun eq => different (index.injective eq))
  · intro i j k u v t hij hik hjk h₁ h₂
    exact htriples (index i) (index j) (index k) u v t
      (fun eq => hij (index.injective eq)) (fun eq => hik (index.injective eq))
      (fun eq => hjk (index.injective eq)) h₁ h₂
  · intro d x h
    apply darts.injective
    apply hrot
    simpa only [rotates] using congrArg darts h
  · intro d x
    rw [tails, tails, horbit, orbit_mem_conjugate darts r rotation rotates]
  · intro d x different internal same
    have oldDifferent : (darts d).1 ≠ (darts x).1 :=
      fun eq => different (index.injective (by simpa only [edge] using eq))
    have oldInternal : n ≤ (tail30 w (darts d)).val := tails d ▸ internal
    have oldSame : tail30 w (darts d) = tail30 w (darts x) := by
      simpa only [tails] using same
    intro eq
    apply halt (darts d) (darts x) oldDifferent oldInternal oldSame
    rw [← rotates, edge, edge, eq]
  · have sameLabels : Finset.univ.image (tail30 paths) =
        Finset.univ.image (tail30 w) := by
      ext label
      simp only [Finset.mem_image, Finset.mem_univ, true_and, tails]
      exact (darts.surjective.exists (p := fun d => tail30 w d = label)).symm
    have sameFaces := orbit_count_conjugate darts
      (fun d => r (across30 d)) (fun d => rotation (across30 d))
      (fun d => by rw [rotates, reverses])
    rw [sameLabels, sameFaces]
    exact heuler

#print axioms valid_reindex_edges

end ThrackleEnumeration
