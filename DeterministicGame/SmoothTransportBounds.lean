module

public import DeterministicGame.PatchTaylor
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Uniform derivative bounds on a compact price box -/

@[expose] public section

open Set
open scoped ContDiff

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compactness gives one bound on the derivatives of a finite family and
one Lipschitz bound for these derivatives on each convex price box. -/
theorem uniform_derivative_bounds {J : Type*} [Fintype J] (f : J → E → ℝ)
    (hf : ∀ j, ContDiff ℝ 2 (f j)) (Q : Set E)
    (hc : IsCompact Q) (hv : Convex ℝ Q) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ j x, x ∈ Q → ‖fderiv ℝ (f j) x‖ ≤ K ∧
        ∀ y ∈ Q, ‖fderiv ℝ (f j) x-fderiv ℝ (f j) y‖ ≤ K*‖x-y‖ := by
  have smooth (j : J) : ContDiff ℝ 1 (fderiv ℝ (f j)) :=
    (hf j).fderiv_right (by norm_num)
  have bound (j : J) : ∃ K ≥ (0:ℝ), ∀ x ∈ Q, ‖fderiv ℝ (f j) x‖ ≤ K ∧
      ‖fderiv ℝ (fderiv ℝ (f j)) x‖ ≤ K := by
    obtain ⟨C,hC⟩ := (hc.image (smooth j).continuous.norm).bddAbove
    obtain ⟨D,hD⟩ := (hc.image ((smooth j).continuous_fderiv (by norm_num)).norm).bddAbove
    refine ⟨max 0 (max C D),le_max_left _ _,fun x hx ↦ ⟨?_,?_⟩⟩
    · exact (hC ⟨x,hx,rfl⟩).trans ((le_max_left C D).trans (le_max_right _ _))
    · exact (hD ⟨x,hx,rfl⟩).trans ((le_max_right C D).trans (le_max_right _ _))
  choose L hL h using bound
  let K := ∑ j, L j
  have top (j : J) : L j ≤ K := Finset.single_le_sum (fun j _ ↦ hL j) (Finset.mem_univ j)
  refine ⟨K,Finset.sum_nonneg (fun j _ ↦ hL j),fun j x hx ↦ ⟨(h j x hx).1.trans (top j),?_⟩⟩
  intro y hy
  exact hv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (smooth j).differentiable (by norm_num) z)
    (fun z hz ↦ (h j z hz).2.trans (top j)) hy hx

/-- Restrict a first derivative with a Lipschitz bound to a radial segment.
The radial remainder estimate then has a coefficient proportional to the
squared displacement. -/
theorem smooth_radial_transport (f : E → ℝ) (hf : Differentiable ℝ f)
    (Q : Set E) (K : ℝ) (hK : 0 ≤ K)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ K*‖x-y‖)
    (w Δ : E) (segment : ∀ t ∈ Icc (0:ℝ) 2, w+t • Δ ∈ Q)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 2) :
    |f (w+r • Δ) - (r*f (w+Δ)+(1-r)*f w)| ≤ 2*K*‖Δ‖^2*|r-1| := by
  let g (t : ℝ) := f (w+t • Δ)
  have derivative (t : ℝ) : HasDerivAt g (fderiv ℝ f (w+t • Δ) Δ) t := by
    have affine : HasDerivAt (fun u : ℝ ↦ w+u • Δ) Δ t := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const Δ).const_add w)
    exact (hf _).hasFDerivAt.comp_hasDerivAt t affine
  have radial (x : ℝ) (hx : x ∈ Icc (0:ℝ) 2) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 2) :
      |deriv g x - deriv g y| ≤ (K*‖Δ‖^2)*|x-y| := by
    rw [(derivative x).deriv,(derivative y).deriv,← sub_apply]
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ f (w+x • Δ)-fderiv ℝ f (w+y • Δ)‖*‖Δ‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ K*‖(w+x • Δ)-(w+y • Δ)‖*‖Δ‖ :=
        mul_le_mul_of_nonneg_right (lip _ (segment x hx) _ (segment y hy)) (norm_nonneg _)
      _ = _ := by rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]; ring
  have h := radial_transport_bound g (fun x _ ↦ (derivative x).differentiableAt)
    (mul_nonneg hK (sq_nonneg ‖Δ‖)) radial hr
  simpa only [g,one_smul,zero_smul,add_zero, mul_assoc] using h

/-- Nonnegative partition weights can be constructed as squares.
Their directional derivatives then have the needed square-root factor. -/
theorem derivative_of_square_bound (f : E → ℝ) {x d : E} (hf : DifferentiableAt ℝ f x)
    (K : ℝ) (hK : ‖fderiv ℝ f x‖ ≤ K) :
    |fderiv ℝ (fun y ↦ (f y)^2) x d| ≤ (2*K)*Real.sqrt ((f x)^2)*‖d‖ := by
  have h := hf.hasFDerivAt.mul hf.hasFDerivAt
  rw [show (fun y ↦ (f y)^2) = f*f by funext y; exact pow_two _,h.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,
    ← two_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq_eq_abs]
  have e := ContinuousLinearMap.le_opNorm (fderiv ℝ f x) d
  rw [Real.norm_eq_abs] at e
  have le := e.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg d))
  have result := mul_le_mul_of_nonneg_left le (show 0 ≤ 2*|f x| by positivity)
  linarith only [result]

#print axioms uniform_derivative_bounds
#print axioms smooth_radial_transport
#print axioms derivative_of_square_bound

end
end DeterministicGame.RegionalOccupation
