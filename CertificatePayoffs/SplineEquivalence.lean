module

public import CertificatePayoffs.SplineAssembly
public import DeterministicGame.BlendedPatch

/-! # The remaining approximation input for the two rational equivalences -/

@[expose] public section

open StochasticGame Set
open scoped ContDiff

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

/-- The approximation assertion used by the rational certificate proof. The
one-step residual must vanish when both the charge and the variance vanish. -/
def ControlledSplineDensity (G : Game I S) (M : ℚ) (m : I → S → ℝ) : Prop :=
  ∀ (base : NominalLowerCertificate G (M : ℝ) m), (∀ s, ContDiff ℝ 2 (base.price s)) →
    HasNominalPatchAgreement (G := G) (M : ℝ) m base.price →
    ∀ e : ℚ, 0 < e → ∃ P, ControlledSplineApproximation base P e

omit [Fintype I] in
private theorem isCompact_rationalPriceBox (M : ℚ) :
    IsCompact (rationalPriceBox (I := I) M).realSet := by
  have eq : (rationalPriceBox (I := I) M).realSet =
      Icc (fun _ : I ↦ -(M : ℝ)) (fun _ : I ↦ (M : ℝ)) := by
    ext w
    change (∀ i, ((-M : ℚ) : ℝ) ≤ w i ∧ w i ≤ (M : ℝ)) ↔ _
    rw [Rat.cast_neg]
    exact forall_and
  rw [eq]
  exact isCompact_Icc

private theorem rational_certificate_of_smooth
    {M : ℚ} {m : I → S → ℝ} (hM : 0 ≤ (M : ℝ)) (s : S)
    (penalty : (I → ℝ) → ℝ) (gap : ℝ) (hg : 0 < gap)
    (base : NominalLowerCertificate G (M : ℝ) m) (smooth : ∀ t, ContDiff ℝ 2 (base.price t))
    (agree : HasNominalPatchAgreement (G := G) (M : ℝ) m base.price)
    (margin : ∀ w, feasibleCeiling (M : ℝ) m s w → gap ≤ base.price s w + penalty w)
    (denseSpline : ControlledSplineDensity G M m) :
    ∃ (cert : RationalSplineCertificate G M m) (d : ℝ), 0 < d ∧
      ∀ w, feasibleCeiling (M : ℝ) m s w → d ≤ cert.price s w + penalty w := by
  obtain ⟨B, hB, bound⟩ := uniform_abs_bound (isCompact_rationalPriceBox (I := I) M)
    base.price (fun t ↦ (smooth t).continuous)
  let scale := 1+2*(M : ℝ)
  let C := 2 + scale*(B+1)+(Fintype.card I : ℝ)*(M : ℝ)^2
  have hs : 0 < scale := by dsimp [scale]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨e, epos, esmall⟩ := exists_rat_btwn (lt_min (zero_lt_one' ℝ)
    (lt_min (one_div_pos.mpr hs) (div_pos (half_pos hg) hC)))
  have eposQ : 0 < e := by exact_mod_cast epos
  have escale : (e : ℝ)*scale ≤ 1 :=
    (le_div_iff₀ hs).mp ((esmall.trans_le (min_le_right _ _)).le.trans (min_le_left _ _))
  have egap : (e : ℝ)*C ≤ gap/2 :=
    (le_div_iff₀ hC).mp ((esmall.trans_le (min_le_right _ _)).le.trans (min_le_right _ _))
  obtain ⟨P, approx⟩ := denseSpline base smooth agree e eposQ
  have hP (t : S) (w : I → ℝ) (hw : feasibleCeiling (M : ℝ) m t w) : P t w ≤ B+1 := by
    have h₀ := (abs_le.1 (approx.near t w hw)).2
    have h₁ := (abs_le.1 (bound t w (feasibleCeiling_mem_rationalPriceBox hw))).2
    have h₂ := esmall.trans_le (min_le_left _ _)
    linarith only [h₀, h₁, h₂]
  obtain ⟨cert, loss⟩ := correct_controlled_spline approx hM epos.le escale (B+1) hP
  refine ⟨cert, gap/2, half_pos hg, fun w hw ↦ ?_⟩
  linarith only [loss s w hw, margin w hw, egap]

/-- The specified-payoff rational equivalence after discharging the
multistate approximation input. -/
theorem no_uniformAtPayoff_iff_rationalSpline_of_density [Nonempty I]
    (M : ℚ) (s : S) (v : I → ℝ) (hM : G.rewardBound < (M : ℝ))
    (denseSpline : ControlledSplineDensity G M (uniformUpperMinmax G)) :
    ¬ UniformAtPayoff G s v ↔
      ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveTargetMargin cert s v := by
  constructor
  · intro failure
    obtain ⟨base, gap, hg, smooth, agree, margin⟩ :=
      (no_uniformAtPayoff_iff_smooth_nominal_certificate (M : ℝ) s v hM).mp failure
    obtain ⟨cert, d, hd, hmargin⟩ := rational_certificate_of_smooth
      (G.rewardBound_nonneg.trans hM.le) s (dist · v) gap hg base smooth agree margin denseSpline
    exact ⟨cert, d, hd, hmargin⟩
  · rintro ⟨cert, positive⟩
    exact not_uniformAtPayoff_of_rationalSpline hM cert positive

/-- The free-target rational equivalence after discharging the same
multistate approximation input. -/
theorem no_uniformAt_iff_rationalSpline_of_density [Nonempty I]
    (M : ℚ) (s : S) (hM : G.rewardBound < (M : ℝ))
    (denseSpline : ControlledSplineDensity G M (uniformUpperMinmax G)) :
    ¬ UniformAt G s ↔
      ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveFreeMargin cert s := by
  constructor
  · intro failure
    obtain ⟨base, gap, hg, smooth, agree, margin⟩ :=
      (no_uniformAt_iff_smooth_nominal_certificate (M : ℝ) s hM).mp failure
    obtain ⟨cert, d, hd, hmargin⟩ := rational_certificate_of_smooth
      (G.rewardBound_nonneg.trans hM.le) s (fun _ ↦ 0) gap hg base smooth agree
      (fun w hw ↦ by simpa only [add_zero] using margin w hw) denseSpline
    exact ⟨cert, d, hd, fun w hw ↦ by simpa only [add_zero] using hmargin w hw⟩
  · rintro ⟨cert, positive⟩
    exact not_uniformAt_of_rationalSpline hM cert positive

end
end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.no_uniformAtPayoff_iff_rationalSpline_of_density
#print axioms DeterministicGame.RegionalOccupation.no_uniformAt_iff_rationalSpline_of_density
