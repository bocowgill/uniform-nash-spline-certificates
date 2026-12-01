module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Transporting a one-step continuation comparison

The same continuation table is used for the prescribed product and every
unilateral override. The identity holds for any law of the actions.
-/

@[expose] public section

open scoped BigOperators

namespace DeterministicGame

variable {A S : Type*} [Fintype A] [Fintype S]

/-- Transport a child ceiling using the ratio of the new row mass to the old one. -/
noncomputable def adjustedCeiling (P Q : A → S → ℝ) (w shift : ℝ)
    (Z : A → S → ℝ) (a : A) (s : S) : ℝ :=
  w + shift + Q a s / P a s * (Z a s - w)

omit [Fintype A] in
theorem row_comparison (P Q : A → S → ℝ) (w shift : ℝ)
    (Z : A → S → ℝ) (a : A)
    (hP : ∑ s, P a s = 1) (hQ : ∑ s, Q a s = 1)
    (support : ∀ s, P a s = 0 → Q a s = 0) :
    ∑ s, P a s * adjustedCeiling P Q w shift Z a s = (∑ s, Q a s * Z a s) + shift := by
  have hr (s : S) : P a s * (Q a s / P a s) = Q a s := by
    by_cases h : P a s = 0
    · simp [h, support s h]
    · rw [mul_comm, div_mul_cancel₀ _ h]
  simp only [adjustedCeiling, mul_add, ← mul_assoc, hr, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hP, hQ, one_mul]
  ring

/-- Any action distribution, including one induced by a pure unilateral override,
preserves the comparison exactly after subtracting the same shift at the parent. -/
theorem expected_slack_eq (P Q : A → S → ℝ) (w shift : ℝ)
    (Z : A → S → ℝ) (x : A → ℝ) (hx : ∑ a, x a = 1)
    (hP : ∀ a, ∑ s, P a s = 1) (hQ : ∀ a, ∑ s, Q a s = 1)
    (support : ∀ a s, P a s = 0 → Q a s = 0) :
    w + shift - ∑ a, x a * (∑ s, P a s * adjustedCeiling P Q w shift Z a s)
      = w - ∑ a, x a * (∑ s, Q a s * Z a s) := by
  simp_rw [row_comparison P Q w shift Z _ (hP _) (hQ _) (support _)]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx, one_mul]
  ring

#print axioms row_comparison
#print axioms expected_slack_eq

end DeterministicGame
