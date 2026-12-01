module

public import CertificatePayoffs.GridOverlap
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Derivative bounds for tensor grid weights

A unit mesh has a single smooth tensor shape. Affine rescaling transfers
bounds for that shape to every grid box. Nonnegativity gives the separate
square-root gradient bound needed at the fixed coarse grid.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped ContDiff

namespace CertificatePayoffs.GridWeights

noncomputable section

private theorem linearization_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hess : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) (x y : E) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  have h₁ : ∀ z, HasFDerivAt f (fderiv ℝ f z) z :=
    fun z ↦ (hf.differentiable (by norm_num) z).hasFDerivAt
  have h₂ : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have lip (z : E) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖z - x‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ h₂ z) (fun z _ ↦ hess z) (mem_univ x) (mem_univ z)
  let g (z : E) := f z - fderiv ℝ f x (z - x)
  have hg (z : E) : HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f x) z := by
    have hi : HasFDerivAt (fun t : E ↦ t - x) (ContinuousLinearMap.id ℝ E) z := by
      simpa only [id_eq] using (hasFDerivAt_sub_const_iff x).2
        (hasFDerivAt_id (𝕜 := ℝ) z)
    have hlin : HasFDerivAt (fun t : E ↦ fderiv ℝ f x (t - x)) (fderiv ℝ f x) z := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        (fderiv ℝ f x).hasFDerivAt.comp z hi
    exact (h₁ z).sub hlin
  have hM : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (hess x)
  have bound (z : E) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖y-x‖ :=
    (lip z).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz) hM)
  have H : ‖g y - g x‖ ≤ (M * ‖y-x‖) * ‖y-x‖ :=
    (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hg z).hasFDerivWithinAt)
    bound
    (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.2 ((dist_eq_norm y x).le))
  have heq : g y - g x = f y - f x - fderiv ℝ f x (y-x) := by
    simp only [g, sub_self, map_zero, sub_zero]
    ring
  simpa only [heq, Real.norm_eq_abs, pow_two, mul_assoc] using H

/-- A globally nonnegative smooth function has a square-root gradient
bound whenever its second derivative is globally bounded. -/
theorem norm_fderiv_le_sqrt_of_nonnegative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (nonneg : ∀ x, 0 ≤ f x) {M : ℝ} (hM : 0 < M)
    (hess : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x : E) :
    ‖fderiv ℝ f x‖ ≤ Real.sqrt (4*M) * Real.sqrt (f x) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let a := fderiv ℝ f x v
  let K := M * ‖v‖ ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let t := -a / (2*K)
  let y := x + t • v
  have hs : y - x = t • v := by dsimp [y]; abel
  have hn : M * ‖y-x‖ ^ 2 = K * t ^ 2 := by
    rw [hs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [K]
    ring
  have upper := (abs_le.mp (linearization_error_le hf hess x y)).2
  rw [hn, hs, map_smul, smul_eq_mul] at upper
  change f y - f x - t*a ≤ K*t^2 at upper
  have hq : 0 ≤ f x + (K*t^2+t*a) := by linarith only [upper,nonneg y]
  have ht : K*t^2+t*a = -a^2 / (4*K) := by
    dsimp only [t]
    field_simp [ne_of_gt hK]
    ring
  rw [ht, neg_div] at hq
  have hsq : a^2 ≤ f x * (4*K) :=
    (div_le_iff₀ (by positivity : 0 < 4*K)).1 (by linarith only [hq])
  have hn₂ : ((Real.sqrt (4*M) * Real.sqrt (f x)) * ‖v‖)^2 = f x*(4*K) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (nonneg x)]
    dsimp only [K]
    ring
  change ‖a‖ ≤ _
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq (hsq.trans_eq hn₂.symm) (by positivity)

variable {I : Type*} [Fintype I]

private def unitShape (x : I → ℝ) : ℝ := ∏ i, CardinalSpline.weight (x i)

private theorem unitShape_contDiff : ContDiff ℝ 2 (unitShape : (I → ℝ) → ℝ) := by
  classical
  have hf (s : Finset I) : ContDiff ℝ 2
      (fun x : I → ℝ ↦ ∏ i ∈ s, CardinalSpline.weight (x i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℝ 2 (fun _ : I → ℝ ↦ (1 : ℝ)))
    | insert i s hi ih =>
      have h : ContDiff ℝ 2 (fun x : I → ℝ ↦ CardinalSpline.weight (x i)) := by
        apply CardinalSpline.weight_contDiff.comp
        fun_prop
      simpa only [Finset.prod_insert hi] using h.mul ih
  exact hf Finset.univ

private theorem unitShape_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : I → ℝ, ‖z‖ ≤ 1 →
      ‖fderiv ℝ unitShape z‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ unitShape) z‖ ≤ C := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ (unitShape : (I → ℝ) → ℝ)) :=
    unitShape_contDiff.fderiv_right (by norm_num)
  have hc := isCompact_closedBall (0 : I → ℝ) 1
  obtain ⟨A, hA⟩ := (hc.image h₁.continuous.norm).bddAbove
  obtain ⟨D, hD⟩ := (hc.image (h₁.continuous_fderiv (by norm_num)).norm).bddAbove
  refine ⟨max 0 (max A D), le_max_left _ _, fun z hz ↦ ⟨?_, ?_⟩⟩
  · exact (hA ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The constant depends on the dimension and on the unit spline only.
The first derivative scales inversely with the mesh and the second
derivative scales inversely with its square. -/
theorem tensorWeight_rescaled_fderiv_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : RationalBox I) (h : ℚ), 0 < h →
      ∀ (k : GridPoint B h) (x : I → ℝ),
        ‖fderiv ℝ (tensorWeight B h k) x‖ ≤ C / (h : ℝ) ∧
        ‖fderiv ℝ (fderiv ℝ (tensorWeight B h k)) x‖ ≤ C / (h : ℝ)^2 := by
  obtain ⟨C, hC, bounds⟩ := unitShape_bounded (I := I)
  refine ⟨C, hC, ?_⟩
  intro B h hh k x
  have hp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  by_cases hdist : dist x (gridCenter B h k) ≤ (h : ℝ)
  swap
  · obtain ⟨_,h₁,h₂⟩ := tensorWeight_derivs_zero B h hh k (lt_of_not_ge hdist)
    constructor
    · rw [h₁, norm_zero]
      exact div_nonneg hC hp.le
    · have hz : ‖(0 : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ)‖ = 0 :=
        ContinuousLinearMap.opNorm_zero
      rw [h₂, hz]
      exact div_nonneg hC (sq_nonneg _)
  let c := gridCenter B h k
  let a := (h : ℝ)⁻¹
  let L : (I → ℝ) →L[ℝ] (I → ℝ) := a • ContinuousLinearMap.id ℝ (I → ℝ)
  let A (y : I → ℝ) := L (y-c)
  let F := (unitShape : (I → ℝ) → ℝ)
  let P : ((I → ℝ) →L[ℝ] ℝ) →L[ℝ] ((I → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (I → ℝ) (I → ℝ) ℝ).flip L
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hL : ‖L‖ ≤ a := by
    dsimp only [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha ContinuousLinearMap.norm_id_le
  have hP : ‖P‖ ≤ ‖L‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖u.comp L‖ ≤ ‖L‖ * ‖u‖
    rw [mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hx : ‖A x‖ ≤ 1 := by
    change ‖a • (x-c)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    have hd : ‖x-c‖ ≤ (h : ℝ) := by simpa only [c, dist_eq_norm] using hdist
    exact (mul_le_mul_of_nonneg_left hd ha).trans_eq (by simp [a, ne_of_gt hp])
  have repr : tensorWeight B h k = F ∘ A := by
    funext y
    unfold tensorWeight F unitShape
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    change y i / (h : ℝ) - ((k i : ℤ) : ℝ) =
      (h : ℝ)⁻¹ * (y i - (h : ℝ)*((k i : ℤ) : ℝ))
    field_simp
  have hA (y : I → ℝ) : HasFDerivAt A L y := by
    have hi : HasFDerivAt (fun z : I → ℝ ↦ z-c) (ContinuousLinearMap.id ℝ (I → ℝ)) y := by
      simpa only [id_eq] using (hasFDerivAt_sub_const_iff c).2
        (hasFDerivAt_id (𝕜 := ℝ) y)
    simpa only [A, Function.comp_def, ContinuousLinearMap.comp_id] using
      L.hasFDerivAt.comp y hi
  have hF₁ : Differentiable ℝ F := unitShape_contDiff.differentiable (by norm_num)
  have hF₂ : Differentiable ℝ (fderiv ℝ F) :=
    (unitShape_contDiff.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have eq₁ : fderiv ℝ (tensorWeight B h k) = P ∘ fderiv ℝ F ∘ A := by
    funext y
    rw [repr, ((hF₁ (A y)).hasFDerivAt.comp y (hA y)).fderiv]
    rfl
  have eq₂ : fderiv ℝ (fderiv ℝ (tensorWeight B h k)) x =
      P.comp ((fderiv ℝ (fderiv ℝ F) (A x)).comp L) := by
    rw [eq₁]
    exact (P.hasFDerivAt.comp x ((hF₂ (A x)).hasFDerivAt.comp x (hA x))).fderiv
  obtain ⟨b₁,b₂⟩ := bounds (A x) hx
  constructor
  · rw [eq₁]
    change ‖(fderiv ℝ F (A x)).comp L‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ F (A x)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * a := mul_le_mul b₁ hL (norm_nonneg _) hC
      _ = C / (h : ℝ) := by rw [div_eq_mul_inv]
  · rw [eq₂]
    calc
      _ ≤ ‖P‖ * ‖(fderiv ℝ (fderiv ℝ F) (A x)).comp L‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ a * (C*a) := mul_le_mul (hP.trans hL)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul b₂ hL (norm_nonneg L) hC))
        (norm_nonneg ((fderiv ℝ (fderiv ℝ F) (A x)).comp L)) ha
      _ = C / (h : ℝ)^2 := by dsimp only [a]; rw [div_eq_mul_inv, ← inv_pow]; ring

/-- At a fixed mesh all tensor weights satisfy the same square-root
gradient bound, on or off their support. -/
theorem tensorWeight_sqrt_gradient_bound (h : ℚ) (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : RationalBox I) (k : GridPoint B h) (x : I → ℝ),
      ‖fderiv ℝ (tensorWeight B h k) x‖ ≤ C * Real.sqrt (tensorWeight B h k x) := by
  obtain ⟨D, _, hD⟩ := tensorWeight_rescaled_fderiv_bounds (I := I)
  let M : ℝ := max 1 (D / (h : ℝ)^2)
  have hM : 0 < M := (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)
  refine ⟨Real.sqrt (4*M), Real.sqrt_nonneg _, fun B k x ↦ ?_⟩
  exact norm_fderiv_le_sqrt_of_nonnegative (tensorWeight_contDiff B h k)
    (tensorWeight_nonneg B h k) hM
    (fun y ↦ (hD B h hh k y).2.trans (le_max_right _ _)) x

end
end CertificatePayoffs.GridWeights

#print axioms CertificatePayoffs.GridWeights.tensorWeight_rescaled_fderiv_bounds
#print axioms CertificatePayoffs.GridWeights.tensorWeight_sqrt_gradient_bound
