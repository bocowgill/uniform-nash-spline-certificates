/- Modified for the rational spline certificate formalization. -/
module

public import DeterministicGame.NominalPriceEnvelope
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Smoothing the exact nominal Bellman lower bounds -/

@[expose] public section

open StochasticGame Set MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance smoothNominalActions (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

private def clamp (m : I → S → ℝ) (s : S) (w : I → ℝ) : I → ℝ :=
  fun i ↦ max (w i) (m i s)

omit [Fintype I] [Fintype S] in
private theorem clamp_mem (m : I → S → ℝ) (s : S) (w : I → ℝ) :
    clamp m s w ∈ orthant m s := fun _ ↦ le_max_right _ _

omit [Fintype I] [Fintype S] in
private theorem clamp_eq (m : I → S → ℝ) (s : S) {w : I → ℝ} (hw : w ∈ orthant m s) :
    clamp m s w = w := funext fun i ↦ max_eq_left (hw i)

omit [Fintype I] [Fintype S] in
private theorem continuous_clamp (m : I → S → ℝ) (s : S) :
    Continuous (clamp m s) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).max continuous_const

private def wide (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ) : ℝ :=
  rightNominalPrice (G := G) M m s (clamp m s w)

private theorem wide_integrable (M : ℝ) (m : I → S → ℝ) (s : S) :
    LocallyIntegrable (wide (G := G) M m s) (volume : Measure (I → ℝ)) := by
  have lsc : LowerSemicontinuous (wide (G := G) M m s) := by
    apply lowerSemicontinuousOn_univ_iff.1
    exact (rightNominalPrice_lowerSemicontinuousOn (G := G) M m s).comp
      (continuous_clamp m s).continuousOn (fun w _ ↦ clamp_mem m s w)
  refine locallyIntegrable_iff.2 (fun K hK ↦ ?_)
  let f (w : I → ℝ) := 1 + ∑ i, (clamp m s w i - m i s)
  have hc : Continuous f := by
    apply continuous_const.add
    exact continuous_finsetSum _ (fun i _ ↦ ((continuous_apply i).comp (continuous_clamp m s)).sub continuous_const)
  obtain ⟨B,hB⟩ := (hK.image hc).bddAbove
  refine Measure.integrableOn_of_bounded (M := B) hK.measure_lt_top.ne lsc.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with w hw
  have nonneg : 0 ≤ wide (G := G) M m s w :=
    rightNominalPrice_margin M m s 0 (fun w hw ↦ by
      apply le_csInf
      · exact ⟨_, NominalTreeCost.timeout hw⟩
      · exact fun _ hv ↦ NominalTreeCost.nonneg G hv) _ (clamp_mem m s w)
  rw [Real.norm_eq_abs, abs_of_nonneg nonneg]
  exact ((rightNominalPrice_certificate (G := G) M m).1 s _ (clamp_mem m s w)).trans (hB ⟨w,hw,rfl⟩)

private theorem sum_integrable {A : Type} [Fintype A]
    (F : A → (I → ℝ) → ℝ) (hf : ∀ a, Integrable (F a) volume) (p : A → ℝ) :
    Integrable (fun y ↦ ∑ a, p a * F a y) volume :=
  integrable_finsetSum _ (fun a _ ↦ (hf a).const_mul (p a))

private theorem mean_integral (s : S) (σ : G.Profile) (f : TreeOutcome G s → (I → ℝ) → ℝ)
    (hf : ∀ a, Integrable (f a) volume) :
    Integrable (fun y ↦ nominalTreeMean G s σ (fun a ↦ f a y)) volume ∧
      (∫ y, nominalTreeMean G s σ (fun a ↦ f a y)) = nominalTreeMean G s σ (fun a ↦ ∫ y, f a y) := by
  have inner (a : G.JointAction s) : Integrable
      (fun y ↦ ∑ t, (G.transition s a t).toReal * f (a,t) y) volume :=
    sum_integrable _ (fun t ↦ hf (a,t)) _
  constructor
  · exact sum_integrable _ inner _
  · unfold nominalTreeMean
    rw [integral_finsetSum _ (fun a _ ↦ (inner a).const_mul _)]
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_const_mul, integral_finsetSum _ (fun t _ ↦ (hf (a,t)).const_mul _)]
    simp only [integral_const_mul]

/-- Smoothing preserves the nominal inequalities and controls the loss of a
root margin with a Lipschitz penalty on the root ceiling. -/
theorem smooth_nominal_certificate_with_penalty
    (M : ℝ) (m : I → S → ℝ) (s₀ : S) (gap δ : ℝ) (hδ : 0 < δ)
    (penalty : (I → ℝ) → ℝ) (L : ℝ≥0) (hpenalty : LipschitzWith L penalty)
    (positive : ∀ w ∈ orthant m s₀, gap ≤ nominalTreePrice G M m s₀ w + penalty w) :
    ∃ U : S → (I → ℝ) → ℝ, (∀ s, ContDiff ℝ 2 (U s)) ∧
    (∀ w ∈ orthant m s₀,
      gap - 3*δ*(Fintype.card I : ℝ) - 3*δ*(L : ℝ) ≤ U s₀ w + penalty w) ∧
    (∀ s t w, (∀ a : I → ℝ, (∀ i, δ ≤ a i ∧ a i ≤ 3*δ) →
      w + a ∈ orthant m s ∧ w + a ∈ orthant m t ∧
        rightNominalPrice (G := G) M m s (w+a) = rightNominalPrice (G := G) M m t (w+a)) →
      U s w = U t w) ∧
    (∀ s w, w ∈ orthant m s → U s w ≤ 1 + ∑ i, (w i - m i s)) ∧
    (∀ s C, s ∈ C → ∀ z ∈ regionalMenu G 0 M C m, ∀ w,
      w ∈ orthant m s → (∀ i, z.2 i ≤ w i) → U s w ≤ ∑ i, (w i - z.1 i)) ∧
    (∀ s w (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ),
      w ∈ orthant m s → (∀ a, Z a ∈ orthant m a.2) →
      (∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) →
      U s w ≤ (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
        nominalTreeMean G s σ (fun a ↦ U a.2 (Z a))) := by
  classical
  let center : I → ℝ := fun _ ↦ -2*δ
  let bump : ContDiffBump center := ⟨δ/2, δ, by linarith, by linarith⟩
  let k := bump.normed (volume : Measure (I → ℝ))
  have kNonneg (y : I → ℝ) : 0 ≤ k y := bump.nonneg_normed _
  have kIntegral : ∫ y, k y = 1 := bump.integral_normed
  have kInt : Integrable k volume := bump.integrable_normed
  have kSupport : HasCompactSupport k := bump.hasCompactSupport_normed
  have inBox (y : I → ℝ) (hy : k y ≠ 0) (i : I) : -3*δ ≤ y i ∧ y i ≤ -δ := by
    have hy' : y ∈ Metric.ball center δ := by
      change y ∈ Metric.ball center bump.rOut
      rw [← bump.support_normed_eq (μ := volume)]
      exact hy
    have hh := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hy') i
    rw [Real.dist_eq] at hh
    dsimp only [center] at hh
    exact ⟨by linarith [(abs_lt.1 hh).1], by linarith [(abs_lt.1 hh).2]⟩
  let F (s : S) (w y : I → ℝ) := k y * (wide (G := G) M m s (w-y) + ∑ i, y i)
  let U (s : S) (w : I → ℝ) := ∫ y, F s w y
  have integralProduct (s : S) (w : I → ℝ) :
      Integrable (fun y ↦ k y * wide (G := G) M m s (w-y)) volume :=
    kSupport.convolutionExists_left (lsmul ℝ ℝ) bump.continuous_normed (wide_integrable (G := G) M m s) w
  have correctionInt : Integrable (fun y ↦ k y * ∑ i, y i) volume := by
    have cont : Continuous (fun y ↦ k y * ∑ i, y i) :=
      bump.continuous_normed.mul (continuous_finsetSum _ (fun i _ ↦ continuous_apply i))
    apply cont.integrable_of_hasCompactSupport
    apply kSupport.mono
    intro y
    contrapose!
    intro hy
    have hz : k y = 0 := Function.notMem_support.1 hy
    simp [hz]
  have integrableF (s : S) (w : I → ℝ) : Integrable (F s w) volume := by
    have he : F s w = (fun y ↦ k y * wide (G := G) M m s (w-y)) + (fun y ↦ k y * ∑ i, y i) := by
      funext y
      exact mul_add ..
    rw [he]
    exact (integralProduct s w).add correctionInt
  have smooth (s : S) : ContDiff ℝ 2 (U s) := by
    have hs := kSupport.contDiff_convolution_left (lsmul ℝ ℝ)
      (μ := volume) (n := 2) bump.contDiff_normed (wide_integrable (G := G) M m s)
    have eq : U s = (fun w ↦ (k ⋆[lsmul ℝ ℝ, volume] wide (G := G) M m s) w +
        ∫ y, k y * ∑ i, y i) := by
      funext w
      simp only [U,F,mul_add,convolution_def,lsmul_apply,smul_eq_mul]
      exact integral_add (integralProduct s w) correctionInt
    rw [eq]
    exact hs.add contDiff_const
  have const_integral (c : ℝ) : (∫ y, k y * c) = c := by
    simp only [mul_comm _ c, integral_const_mul, kIntegral, mul_one]
  have shifted_mem (s : S) (w : I → ℝ) (hw : w ∈ orthant m s) (y : I → ℝ) (hy : k y ≠ 0) :
      w-y ∈ orthant m s := by
    intro i
    change m i s ≤ w i - y i
    linarith only [hw i, (inBox y hy i).2, hδ]
  have unchanged (s : S) (w : I → ℝ) (hw : w ∈ orthant m s) (y : I → ℝ) (hy : k y ≠ 0) :
      wide (G := G) M m s (w-y) = rightNominalPrice (G := G) M m s (w + -y) := by
    unfold wide
    rw [clamp_eq m s (shifted_mem s w hw y hy), sub_eq_add_neg]
  have eq (s : S) (w : I → ℝ) (hw : w ∈ orthant m s) (y : I → ℝ) (hy : k y ≠ 0) :
      F s w y = k y * (rightNominalPrice (G := G) M m s (w + -y) - ∑ i, (-y) i) := by
    simp only [F, unchanged s w hw y hy, Pi.neg_apply, Finset.sum_neg_distrib, sub_neg_eq_add]
  have rightPositive (w : I → ℝ) (hw : w ∈ orthant m s₀) :
      gap ≤ rightNominalPrice (G := G) M m s₀ w + penalty w := by
    have shiftLimit : Filter.Tendsto (fun n ↦ shiftedCeiling n w) Filter.atTop (𝓝 w) := by
      apply tendsto_pi_nhds.2
      intro i
      have const : Filter.Tendsto (fun _ : ℕ ↦ w i) Filter.atTop (𝓝 (w i)) :=
        tendsto_const_nhds
      simpa only [shiftedCeiling, add_zero] using const.add tendsto_one_div_add_atTop_nhds_zero_nat
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((tendsto_rightNominalPrice M m s₀ hw).add
        (hpenalty.continuous.continuousAt.tendsto.comp shiftLimit))
    intro n
    exact positive _ (fun i ↦ (hw i).trans (le_add_of_nonneg_right (by positivity)))
  refine ⟨U,smooth,?_,?_,?_,?_,?_⟩
  · intro w hw
    rw [← sub_le_iff_le_add, ← const_integral
      (gap - 3*δ*(Fintype.card I : ℝ) - 3*δ*(L : ℝ) - penalty w)]
    apply integral_mono (kInt.mul_const _) (integrableF _ _)
    intro y
    by_cases hy : k y = 0
    · simp [F,hy]
    · have hw' := shifted_mem s₀ w hw y hy
      have hp := rightPositive _ hw'
      have hdist : dist (w-y) w ≤ 3*δ := by
        apply (dist_pi_le_iff (by positivity)).2
        intro i
        rw [Real.dist_eq]
        change |w i - y i - w i| ≤ 3*δ
        rw [show w i - y i - w i = -y i by ring, abs_of_nonneg]
        · linarith only [(inBox y hy i).1]
        · linarith only [hδ, (inBox y hy i).2]
      have changePenalty := (hpenalty.dist_le_mul (w-y) w).trans
        (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
      rw [Real.dist_eq] at changePenalty
      have hpen := (le_abs_self _).trans changePenalty
      have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ (inBox y hy i).1)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      unfold F
      rw [unchanged s₀ w hw y hy]
      apply mul_le_mul_of_nonneg_left _ (kNonneg y)
      rw [← sub_eq_add_neg]
      nlinarith only [hp, hs, hpen]
  · intro s t w hagree
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      by_cases hy : k y = 0
      · simp [F,hy]
      have box (i : I) : δ ≤ (-y) i ∧ (-y) i ≤ 3*δ := by
        have h := inBox y hy i
        change δ ≤ -y i ∧ -y i ≤ 3*δ
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      obtain ⟨hs,ht,he⟩ := hagree (-y) box
      have hs' : w-y ∈ orthant m s := by simpa only [sub_eq_add_neg] using hs
      have ht' : w-y ∈ orthant m t := by simpa only [sub_eq_add_neg] using ht
      dsimp only [F, wide]
      rw [clamp_eq m s hs', clamp_eq m t ht', sub_eq_add_neg, he]
  · intro s w hw
    rw [← const_integral (1 + ∑ i, (w i - m i s))]
    apply integral_mono (integrableF _ _) (kInt.mul_const _)
    intro y
    by_cases hy : k y = 0
    · simp [F,hy]
    rw [eq s w hw y hy]
    exact mul_le_mul_of_nonneg_left
      ((rightNominalPrice_translated (G := G) M m (-y) (fun i ↦ by have h := (inBox y hy i).2; change 0 ≤ -y i; linarith)).1 s w hw)
      (kNonneg y)
  · intro s C hs z hz w hw hc
    rw [← const_integral (∑ i, (w i - z.1 i))]
    apply integral_mono (integrableF _ _) (kInt.mul_const _)
    intro y
    by_cases hy : k y = 0
    · simp [F,hy]
    rw [eq s w hw y hy]
    exact mul_le_mul_of_nonneg_left
      ((rightNominalPrice_translated (G := G) M m (-y) (fun i ↦ by have h := (inBox y hy i).2; change 0 ≤ -y i; linarith)).2.1
        s C hs z hz w hw hc) (kNonneg y)
  · intro s w σ Z hw hZ hc
    let loss := ∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))
    let child (a : TreeOutcome G s) := F a.2 (Z a)
    have box := mean_integral s σ child (fun a ↦ integrableF a.2 (Z a))
    have right : loss + nominalTreeMean G s σ (fun a ↦ U a.2 (Z a)) =
        ∫ y, k y * loss + nominalTreeMean G s σ (fun a ↦ child a y) := by
      rw [integral_add (kInt.mul_const _) box.1, const_integral, box.2]
    change U s w ≤ loss + _
    rw [right]
    apply integral_mono (integrableF _ _) ((kInt.mul_const _).add box.1)
    intro y
    by_cases hy : k y = 0
    · simp [F, child, hy, nominalTreeMean]
    let V (s : S) (w : I → ℝ) :=
      rightNominalPrice (G := G) M m s (w + -y) - ∑ i, (-y) i
    have ht := (rightNominalPrice_translated (G := G) M m (-y) (fun i ↦ by have h := (inBox y hy i).2; change 0 ≤ -y i; linarith)).2.2
      s w σ Z hw hZ hc
    have hchild (a : TreeOutcome G s) : child a y = k y * V a.2 (Z a) := eq _ _ (hZ a) y hy
    change F s w y ≤ k y * loss + nominalTreeMean G s σ (fun a ↦ child a y)
    rw [eq s w hw y hy]
    simp only [hchild]
    have linear : nominalTreeMean G s σ (fun a ↦ k y * V a.2 (Z a)) =
        k y * nominalTreeMean G s σ (fun a ↦ V a.2 (Z a)) := by
      unfold nominalTreeMean
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [linear, ← mul_add]
    exact mul_le_mul_of_nonneg_left ht (kNonneg y)

/-- Smoothing preserves the exact local inequalities and loses at most the
coordinate sum of the common shift when there is no root penalty. -/
theorem smooth_nominal_certificate (M : ℝ) (m : I → S → ℝ) (s₀ : S) (gap δ : ℝ)
    (hδ : 0 < δ) (positive : ∀ w ∈ orthant m s₀, gap ≤ nominalTreePrice G M m s₀ w) :
    ∃ U : S → (I → ℝ) → ℝ, (∀ s, ContDiff ℝ 2 (U s)) ∧
    (∀ w ∈ orthant m s₀, gap - 3*δ*(Fintype.card I : ℝ) ≤ U s₀ w) ∧
    (∀ s t w, (∀ a : I → ℝ, (∀ i, δ ≤ a i ∧ a i ≤ 3*δ) →
      w + a ∈ orthant m s ∧ w + a ∈ orthant m t ∧
        rightNominalPrice (G := G) M m s (w+a) = rightNominalPrice (G := G) M m t (w+a)) →
      U s w = U t w) ∧
    (∀ s w, w ∈ orthant m s → U s w ≤ 1 + ∑ i, (w i - m i s)) ∧
    (∀ s C, s ∈ C → ∀ z ∈ regionalMenu G 0 M C m, ∀ w,
      w ∈ orthant m s → (∀ i, z.2 i ≤ w i) → U s w ≤ ∑ i, (w i - z.1 i)) ∧
    (∀ s w (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ),
      w ∈ orthant m s → (∀ a, Z a ∈ orthant m a.2) →
      (∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) →
      U s w ≤ (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
        nominalTreeMean G s σ (fun a ↦ U a.2 (Z a))) := by
  simpa only [NNReal.coe_zero, mul_zero, sub_zero, add_zero] using
    smooth_nominal_certificate_with_penalty (G := G) M m s₀ gap δ hδ
      (fun _ ↦ 0) 0 (LipschitzWith.const (α := I → ℝ) (0 : ℝ))
      (fun w hw ↦ by simpa using positive w hw)

#print axioms smooth_nominal_certificate
#print axioms smooth_nominal_certificate_with_penalty

end
end DeterministicGame.RegionalOccupation
