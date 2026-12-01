module

public import Mathlib.Analysis.Real.Sqrt

/-! # Pairwise overlap bounds for identification on a finite timeout event

The product identity uses masses and remains meaningful on paths where an
honest prescription has zero probability. It is the Cauchy–Schwarz step in
the finite version of Alon, Gunby, He, Shmaya, and Solan's deviator test.
-/

@[expose] public section

namespace DeterministicGame

/-- Multiplication of the two single-override path masses equals the
honest mass times the double-override mass. The chance weight is common
to all four terms. No division by an honest probability is needed. -/
theorem independent_double_override_mass {I : Type*} [Fintype I] [DecidableEq I]
    (chance : ℝ) (p r : I → ℝ) {i j : I} (hne : i ≠ j) :
    (chance * ∏ k, Function.update p i (r i) k) *
      (chance * ∏ k, Function.update p j (r j) k) =
    (chance * ∏ k, p k) * (chance * ∏ k, Function.update (Function.update p i (r i)) j (r j) k) := by
  rw [mul_mul_mul_comm chance _ chance, mul_mul_mul_comm chance _ chance]
  simp only [← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  by_cases hi : k = i
  · subst k
    simp only [Function.update_self, Function.update_of_ne hne]
    exact mul_comm _ _
  · by_cases hj : k = j
    · subst k
      simp only [Function.update_self, Function.update_of_ne hne.symm]
    · simp only [Function.update_of_ne hi, Function.update_of_ne hj]

/-- On a common finite event, the mass on which either of two candidates
can be the deviator is bounded in terms of honest and double-override mass. -/
theorem timeout_overlap {A : Type*} (bad : Finset A) (honest left right both : A → ℝ)
    (hh : ∀ a, 0 ≤ honest a) (hl : ∀ a, 0 ≤ left a) (hr : ∀ a, 0 ≤ right a)
    (hb : ∀ a, 0 ≤ both a)
    (factor : ∀ a ∈ bad, left a * right a = honest a * both a) :
    (∑ a ∈ bad, min (left a) (right a)) ^ 2 ≤
      (∑ a ∈ bad, honest a) * (∑ a ∈ bad, both a) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul bad
  · intro a _
    exact hh a
  · intro a _
    exact hb a
  · intro a ha
    rw [← factor a ha]
    by_cases he : left a ≤ right a
    · rw [min_eq_left he, sq]
      exact mul_le_mul_of_nonneg_left he (hl a)
    · rw [min_eq_right (le_of_not_ge he), sq]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge he) (hr a)

/-- A deterministic maximal-probability label makes at most twice the
error of the statistical mixed label on any leaf. -/
theorem timeout_round_label {I : Type*} [Fintype I] [DecidableEq I]
    (prob : I → ℝ) (hp : ∀ i, 0 ≤ prob i) (mass : ∑ i, prob i = 1)
    {choice actual : I} (hmax : prob actual ≤ prob choice) :
    (if choice ≠ actual then (1 : ℝ) else 0) ≤ 2 * (1 - prob actual) := by
  classical
  by_cases hne : choice = actual
  · have hle := Finset.single_le_sum (f := prob)
      (fun i _ ↦ hp i) (Finset.mem_univ actual)
    rw [mass] at hle
    simp only [hne, ne_eq, not_true_eq_false, ite_false]
    linarith only [hle]
  · have hle : prob choice + prob actual ≤ 1 := by
      rw [← mass, ← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ ↦ hp i)
    rw [ite_eq_left hne]
    linarith only [hle, hmax]

#print axioms independent_double_override_mass
#print axioms timeout_overlap
#print axioms timeout_round_label

end DeterministicGame
