module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic

/-! # A smooth rational grid weight

The integer translates of the weight have two nonzero candidates on each unit
interval. The polynomial pieces have rational coefficients. This is the
one-dimensional ingredient for tensor-product partitions on rational boxes.
-/

@[expose] public section

namespace CertificatePayoffs.CardinalSpline

open Filter Polynomial Set
open scoped Topology

/-- The quintic smoothstep polynomial on the unit interval. -/
def smoothstep (x : ℝ) : ℝ := 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5

theorem smoothstep_reflect (x : ℝ) : smoothstep (1 - x) = 1 - smoothstep x := by
  unfold smoothstep
  ring

theorem smoothstep_nonneg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : 0 ≤ smoothstep x := by
  have hc : 0 ≤ 1 - x := sub_nonneg.mpr hx₁
  calc
    0 ≤ x ^ 3 * (10 * (1 - x) ^ 2 + 5 * x * (1 - x) + x ^ 2) := by positivity
    _ = smoothstep x := by unfold smoothstep; ring

theorem smoothstep_le_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : smoothstep x ≤ 1 := by
  have h := smoothstep_nonneg (sub_nonneg.mpr hx₁) (by linarith : 1 - x ≤ 1)
  rw [smoothstep_reflect] at h
  exact sub_nonneg.mp h

noncomputable section

/-- Extend smoothstep as zero to the left and one to the right. -/
def clippedStep (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1 else smoothstep x

theorem clippedStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : clippedStep x = 0 := by
  simp [clippedStep, hx]

theorem clippedStep_of_one_le {x : ℝ} (hx : 1 ≤ x) : clippedStep x = 1 := by
  have h : ¬ x ≤ 0 := by linarith
  simp [clippedStep, hx, h]

theorem clippedStep_eq_smoothstep {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    clippedStep x = smoothstep x := by
  rcases hx₀.eq_or_lt with h | h
  · rw [← h]
    norm_num [clippedStep, smoothstep]
  rcases hx₁.eq_or_lt with h₁ | h₁
  · rw [h₁]
    norm_num [clippedStep, smoothstep]
  · simp [clippedStep, not_le.mpr h, not_le.mpr h₁]

theorem clippedStep_reflect (x : ℝ) : clippedStep (1 - x) = 1 - clippedStep x := by
  by_cases h₀ : x ≤ 0
  · rw [clippedStep_of_nonpos h₀, clippedStep_of_one_le (by linarith), sub_zero]
  by_cases h₁ : 1 ≤ x
  · rw [clippedStep_of_one_le h₁, clippedStep_of_nonpos (by linarith), sub_self]
  · rw [clippedStep_eq_smoothstep (by linarith) (by linarith),
      clippedStep_eq_smoothstep (by linarith) (by linarith), smoothstep_reflect]

/-- A compactly supported weight centered at zero. -/
def weight (x : ℝ) : ℝ := clippedStep (x + 1) - clippedStep x

theorem weight_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : weight x = 0 := by
  rw [weight, clippedStep_of_nonpos (by linarith), clippedStep_of_nonpos (by linarith), sub_zero]

theorem weight_of_one_le {x : ℝ} (hx : 1 ≤ x) : weight x = 0 := by
  rw [weight, clippedStep_of_one_le (by linarith), clippedStep_of_one_le hx, sub_self]

theorem weight_left {x : ℝ} (hx₀ : -1 ≤ x) (hx₁ : x ≤ 0) :
    weight x = smoothstep (x + 1) := by
  rw [weight, clippedStep_eq_smoothstep (by linarith) (by linarith),
    clippedStep_of_nonpos hx₁, sub_zero]

theorem weight_right {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    weight x = 1 - smoothstep x := by
  rw [weight, clippedStep_of_one_le (by linarith), clippedStep_eq_smoothstep hx₀ hx₁]

theorem weight_nonneg (x : ℝ) : 0 ≤ weight x := by
  rcases le_total x (-1) with h | h
  · rw [weight_of_le_neg_one h]
  rcases le_total x 0 with h₀ | h₀
  · rw [weight_left h h₀]
    exact smoothstep_nonneg (by linarith) (by linarith)
  rcases le_total x 1 with h₁ | h₁
  · rw [weight_right h₀ h₁]
    exact sub_nonneg.mpr (smoothstep_le_one h₀ h₁)
  · rw [weight_of_one_le h₁]

theorem weight_neg (x : ℝ) : weight (-x) = weight x := by
  unfold weight
  rw [show -x + 1 = 1 - x by ring, clippedStep_reflect x,
    show -x = 1 - (x + 1) by ring, clippedStep_reflect (x + 1)]
  ring

/-- On a unit interval the two adjacent translates sum to one. -/
theorem weight_adjacent {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    weight x + weight (x - 1) = 1 := by
  rw [weight_right hx₀ hx₁, weight_left (by linarith) (by linarith), sub_add_cancel]
  ring

private theorem posPow_hasDerivAt (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ (n + 1))
      ((n + 1 : ℝ) * (max x 0) ^ n) x := by
  have hn₀ : n ≠ 0 := by omega
  by_cases hx : x < 0
  · rw [max_eq_right hx.le, zero_pow hn₀, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]
  by_cases hx₀ : 0 < x
  · rw [max_eq_left hx₀.le]
    have h := hasDerivAt_pow (n + 1) x
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx₀] with y hy
    rw [max_eq_left hy.le]
  have hzero : x = 0 := le_antisymm (le_of_not_gt hx₀) (le_of_not_gt hx)
  subst x
  simp only [max_self, zero_pow hn₀, mul_zero]
  have neg : HasDerivWithinAt (fun t : ℝ ↦ (max t 0) ^ (n + 1))
      0 (Iic (0 : ℝ)) 0 := by
    apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr_of_mem
    · intro t ht
      simp [max_eq_right ht]
    · exact le_rfl
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) 0 0 := by
    simpa only [Nat.add_sub_cancel, zero_pow hn₀, mul_zero] using
      hasDerivAt_pow (n + 1) (0 : ℝ)
  have pos : HasDerivWithinAt (fun t : ℝ ↦ (max t 0) ^ (n + 1))
      0 (Ici (0 : ℝ)) 0 := by
    apply hp.hasDerivWithinAt.congr_of_mem
    · intro t ht
      rw [max_eq_left ht]
    · exact le_rfl
  have cover : Iic (0 : ℝ) ∪ Ici (0 : ℝ) = univ := by
    ext t
    exact iff_true_intro (le_total t 0)
  exact (neg.union pos).hasDerivAt (by rw [cover]; exact univ_mem)

private theorem posPow_deriv (n : ℕ) (hn : 1 ≤ n) :
    deriv (fun x : ℝ ↦ (max x 0) ^ (n + 1)) =
      fun x ↦ (n + 1 : ℝ) * (max x 0) ^ n :=
  funext fun x ↦ (posPow_hasDerivAt n hn x).deriv

private theorem posPow_contDiff_one (n : ℕ) (hn : 1 ≤ n) :
    ContDiff ℝ 1 (fun x : ℝ ↦ (max x 0) ^ (n + 1)) := by
  refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (posPow_hasDerivAt n hn x).differentiableAt, ?_⟩
  rw [posPow_deriv n hn]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow n)

private theorem posPow_contDiff_two (n : ℕ) (hn : 2 ≤ n) :
    ContDiff ℝ 2 (fun x : ℝ ↦ (max x 0) ^ (n + 1)) := by
  have hn₁ : 1 ≤ n := by omega
  have hn₂ : 1 ≤ n - 1 := by omega
  have heq : n - 1 + 1 = n := by omega
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (posPow_hasDerivAt n hn₁ x).differentiableAt, by simp, ?_⟩
  rw [posPow_deriv n hn₁]
  have hc := posPow_contDiff_one (n - 1) hn₂
  rw [heq] at hc
  exact (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ (n + 1 : ℝ))).mul hc

private theorem clippedStep_eq_truncated_powers :
    clippedStep = fun x ↦
      (10 * (max x 0) ^ 3 - 15 * (max x 0) ^ 4 + 6 * (max x 0) ^ 5) -
        (10 * (max (x - 1) 0) ^ 3 + 15 * (max (x - 1) 0) ^ 4 +
          6 * (max (x - 1) 0) ^ 5) := by
  funext x
  by_cases h₀ : x ≤ 0
  · have hs : x - 1 ≤ 0 := by linarith
    simp [clippedStep_of_nonpos h₀, max_eq_right h₀, max_eq_right hs]
  have hx : 0 ≤ x := le_of_lt (lt_of_not_ge h₀)
  by_cases h₁ : 1 ≤ x
  · rw [clippedStep_of_one_le h₁, max_eq_left hx, max_eq_left (sub_nonneg.mpr h₁)]
    ring
  · have hx₁ : x ≤ 1 := le_of_lt (lt_of_not_ge h₁)
    rw [clippedStep_eq_smoothstep hx hx₁, max_eq_left hx, max_eq_right (sub_nonpos.mpr hx₁)]
    simp [smoothstep]

theorem clippedStep_contDiff : ContDiff ℝ 2 clippedStep := by
  rw [clippedStep_eq_truncated_powers]
  have h₃ := posPow_contDiff_two 2 (by decide)
  have h₄ := posPow_contDiff_two 3 (by decide)
  have h₅ := posPow_contDiff_two 4 (by decide)
  have hc (r : ℝ) : ContDiff ℝ 2 (fun _ : ℝ ↦ r) := contDiff_const
  have hid : ContDiff ℝ 2 (fun x : ℝ ↦ x) := contDiff_id
  have hin : ContDiff ℝ 2 (fun x : ℝ ↦ x - 1) := hid.sub (hc 1)
  exact ((((hc 10).mul h₃).sub ((hc 15).mul h₄)).add ((hc 6).mul h₅)).sub
    ((((hc 10).mul (h₃.comp hin)).add ((hc 15).mul (h₄.comp hin))).add
      ((hc 6).mul (h₅.comp hin)))

theorem weight_contDiff : ContDiff ℝ 2 weight := by
  have hid : ContDiff ℝ 2 (fun x : ℝ ↦ x) := contDiff_id
  have hc : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  exact (clippedStep_contDiff.comp (hid.add hc)).sub clippedStep_contDiff

/-- Substitute a rational polynomial into the smoothstep polynomial. -/
def smoothstepPolynomial (p : Polynomial ℚ) : Polynomial ℚ :=
  C 10 * p ^ 3 - C 15 * p ^ 4 + C 6 * p ^ 5

@[simp] theorem eval_smoothstepPolynomial (p : Polynomial ℚ) (x : ℝ) :
    (smoothstepPolynomial p).eval₂ (Rat.castHom ℝ) x =
      smoothstep (p.eval₂ (Rat.castHom ℝ) x) := by
  simp [smoothstepPolynomial, smoothstep, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow]

/-- The rational polynomial for the left half of the support. -/
def leftPolynomial : Polynomial ℚ := smoothstepPolynomial (X + 1)

/-- The rational polynomial for the right half of the support. -/
def rightPolynomial : Polynomial ℚ := 1 - smoothstepPolynomial X

theorem weight_left_polynomial {x : ℝ} (hx₀ : -1 ≤ x) (hx₁ : x ≤ 0) :
    weight x = leftPolynomial.eval₂ (Rat.castHom ℝ) x := by
  rw [weight_left hx₀ hx₁]
  simp [leftPolynomial, eval₂_add]

theorem weight_right_polynomial {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    weight x = rightPolynomial.eval₂ (Rat.castHom ℝ) x := by
  rw [weight_right hx₀ hx₁]
  simp [rightPolynomial, eval₂_sub]

end

end CertificatePayoffs.CardinalSpline
