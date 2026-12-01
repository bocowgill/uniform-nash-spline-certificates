module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Calculus estimates for blending splines -/

@[expose] public section

open scoped ContDiff

namespace CertificatePayoffs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_iteratedFDeriv_two (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem norm_fderiv_mul_le {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ‖fderiv ℝ (fun y ↦ f y*g y) x‖ ≤ ‖fderiv ℝ f x‖*‖g x‖ + ‖f x‖*‖fderiv ℝ g x‖ := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (n := 1) (by norm_num)
  simp [Finset.sum_range_succ, norm_iteratedFDeriv_zero, add_comm] at h
  exact h

theorem norm_fderiv2_mul_le {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y*g y)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) x‖*‖g x‖ + 2*‖fderiv ℝ f x‖*‖fderiv ℝ g x‖ +
        ‖f x‖*‖fderiv ℝ (fderiv ℝ g) x‖ := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_two] at h
  simpa only [Real.norm_eq_abs, add_assoc, add_left_comm, add_comm] using h

theorem spline_fderiv_sub {f g : E → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fun y ↦ f y-g y) x = fderiv ℝ f x - fderiv ℝ g x :=
  fderiv_fun_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)

theorem spline_fderiv2_sub {f g : E → F} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y-g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  rw [show fderiv ℝ (fun y ↦ f y-g y) = fun y ↦ fderiv ℝ f y-fderiv ℝ g y from
    funext (spline_fderiv_sub hf hg)]
  exact fderiv_fun_sub
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)

theorem spline_fderiv_sum {J : Type*} (s : Finset J) (f : J → E → F)
    (smooth : ∀ j ∈ s, ContDiff ℝ 2 (f j)) (x : E) :
    fderiv ℝ (fun y ↦ ∑ j ∈ s, f j y) x = ∑ j ∈ s, fderiv ℝ (f j) x :=
  fderiv_fun_sum fun j hj ↦ (smooth j hj).differentiable (by norm_num) x

theorem spline_fderiv2_sum {J : Type*} (s : Finset J) (f : J → E → F)
    (smooth : ∀ j ∈ s, ContDiff ℝ 2 (f j)) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ∑ j ∈ s, f j y)) x =
      ∑ j ∈ s, fderiv ℝ (fderiv ℝ (f j)) x := by
  rw [show fderiv ℝ (fun y ↦ ∑ j ∈ s, f j y) = fun y ↦ ∑ j ∈ s, fderiv ℝ (f j) y from
    funext (spline_fderiv_sum s f smooth)]
  exact fderiv_fun_sum fun j hj ↦
    ((smooth j hj).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x

end CertificatePayoffs
