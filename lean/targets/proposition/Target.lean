import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range

abbrev P30 := ℝ × ℝ

def drawing30 {n m : ℕ} (p : Fin n → P30) (a b : Fin m → Fin n)
    (c : Fin m → ℝ → P30) : Prop :=
  Function.Injective p ∧ (∀ i, a i < b i) ∧
  Function.Injective (fun i => (a i, b i)) ∧
  (∀ i, c i 0 = p (a i) ∧ c i 1 = p (b i) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c i) ∧ Set.InjOn (c i) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (c i) t ≠ 0) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ v, c i t ≠ p v) ∧
  ∀ i j, i ≠ j →
    (∃! z : ℝ × ℝ, z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      c i z.1 = c j z.2) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, c i t = c j u →
      ∀ r : ℝ, deriv (c i) t ≠ r • deriv (c j) u

def possible30 (n m : ℕ) : Prop :=
  ∃ (p : Fin n → P30) (a b : Fin m → Fin n) (c : Fin m → ℝ → P30),
    drawing30 p a b c

abbrev Label30 (n m : ℕ) := Fin (n + m*m)
abbrev Path30 (n m : ℕ) := Fin m → Fin (m+2) → Label30 n m
abbrev Dart30 (m : ℕ) := Fin m × Fin (m+1) × Bool

def tail30 {n m : ℕ} (w : Path30 n m) (d : Dart30 m) : Label30 n m :=
  w d.1 (if d.2.2 then d.2.1.succ else d.2.1.castSucc)

def across30 {m : ℕ} (d : Dart30 m) : Dart30 m := (d.1,d.2.1,!d.2.2)

def orbit30 {m : ℕ} (r : Dart30 m → Dart30 m) (d : Dart30 m) : Finset (Dart30 m) :=
  (Finset.range (2*m*(m+1)+1)).image (fun k => (r^[k]) d)

def valid30 {n m : ℕ} (w : Path30 n m) (r : Dart30 m → Dart30 m) : Bool :=
  decide ((∀ i u v, w i u = w i v → u = v)) &&
  decide ((∀ i u, (w i u).val < n ↔ u = 0 ∨ u = Fin.last (m+1))) &&
  decide ((∀ i, w i 0 < w i (Fin.last (m+1)))) &&
  decide ((∀ i j, i ≠ j →
      ((Finset.univ.image (w i)) ∩ (Finset.univ.image (w j))).card = 1)) &&
  decide ((∀ i j k u v t, i ≠ j → i ≠ k → j ≠ k →
      w i u = w j v → w i u = w k t → (w i u).val < n)) &&
  decide ((∀ d e, r d = r e → d = e)) &&
  decide ((∀ d e, tail30 w d = tail30 w e ↔ e ∈ orbit30 r d)) &&
  decide ((∀ d e, d.1 ≠ e.1 → n ≤ (tail30 w d).val → tail30 w d = tail30 w e →
      (r d).1 ≠ d.1)) &&
  decide ((Finset.univ.image (tail30 w)).card +
      (Finset.univ.image (orbit30 (fun d => r (across30 d)))).card = m*(m+1)+2)

def accepts30 (n m : ℕ) : Bool :=
  decide (m = 0) || decide (∃ (w : Path30 n m) (r : Dart30 m → Dart30 m), valid30 w r = true)

def answer30 (n : ℕ) : ℕ :=
  ((Finset.range (n*n+1)).filter (fun m => accepts30 n m)).sup id

def wishpool_target_prop : Prop :=
  ∀ n, possible30 n (answer30 n) ∧ ∀ m, possible30 n m → m ≤ answer30 n