module

public import DeterministicGame.SmoothTransportBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Directional Taylor bounds for the blended rank -/

@[expose] public section

open Set ContinuousLinearMap
open scoped ContDiff

namespace DeterministicGame.RegionalOccupation

noncomputable section

theorem smooth_first_order_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : Differentiable ℝ f)
    (Q : Set E) (K : ℝ) (hK : 0 ≤ K)
    (lip : ∀ x ∈ Q, ∀ y ∈ Q, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ K*‖x-y‖)
    (w d : E) (segment : ∀ t ∈ Icc (0:ℝ) 1, w+t • d ∈ Q) :
    f (w+d) - f w ≤ fderiv ℝ f w d + K*‖d‖^2 := by
  let g (t : ℝ) := f (w+t • d)
  have derivative (t : ℝ) : HasDerivAt g (fderiv ℝ f (w+t • d) d) t := by
    have affine : HasDerivAt (fun u : ℝ ↦ w+u • d) d t := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const d).const_add w)
    exact (hf _).hasFDerivAt.comp_hasDerivAt t affine
  have hd : Differentiable ℝ g := fun t ↦ (derivative t).differentiableAt
  obtain ⟨t, ht, hv⟩ := exists_deriv_eq_slope g (zero_lt_one : (0:ℝ) < 1)
    hd.continuous.continuousOn hd.differentiableOn
  have h0 : w ∈ Q := by simpa using segment 0 ⟨le_rfl,zero_le_one⟩
  have e : f (w+d)-f w = fderiv ℝ f (w+t • d) d := by
    simpa only [(derivative t).deriv,g,zero_smul,one_smul,add_zero,sub_zero,div_one] using hv.symm
  have hn : ‖fderiv ℝ f (w+t • d) - fderiv ℝ f w‖ ≤ K * ‖d‖ := calc
    _ ≤ K*‖w+t • d-w‖ := lip _ (segment t ⟨ht.1.le,ht.2.le⟩) _ h0
    _ = K*(t*‖d‖) := by rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2.le) hK
  have he := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (w+t • d) - fderiv ℝ f w) d).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg d))
  rw [sub_apply,Real.norm_eq_abs] at he
  rw [e]
  linarith only [(le_abs_self _).trans he, show (K*‖d‖)*‖d‖ = K*‖d‖^2 by ring]

variable {I : Type} [Fintype I]

open scoped Classical in
theorem directional_eq_sum (L : (I → ℝ) →L[ℝ] ℝ) (d : I → ℝ) :
    L d = ∑ i, (L (Pi.single i 1))*d i := by
  classical
  have he : (∑ i, d i • Pi.single i (1:ℝ)) = d := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  nth_rw 1 [← he]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem supNorm_le_square_sum (d : I → ℝ) : ‖d‖ ≤ √(∑ i, d i^2) := by
  classical
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i ↦ d i^2)
    (fun i _ ↦ sq_nonneg (d i)) (Finset.mem_univ i))

#print axioms smooth_first_order_bound
#print axioms directional_eq_sum

end
end DeterministicGame.RegionalOccupation
