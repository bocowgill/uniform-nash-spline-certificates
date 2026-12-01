module

public import CertificatePayoffs.RationalCorrection

/-! # Turning a controlled piecewise-polynomial approximation into a certificate -/

@[expose] public section

open StochasticGame
open scoped ContDiff

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- The analytic estimate needed from the multistate patch construction.
A uniform error alone would accumulate along arbitrarily deep trees. -/
structure ControlledSplineApproximation
    {M : ℚ} {m : I → S → ℝ} (base : NominalLowerCertificate G (M : ℝ) m)
    (P : S → (I → ℝ) → ℝ) (e : ℚ) : Prop where
  smooth : ∀ s, ContDiff ℝ 2 (P s)
  pieces : ∀ s, CertificatePayoffs.RationalPiecewiseOn
    (rationalPriceBox (I := I) M).realSet (P s)
  near : ∀ s w, feasibleCeiling (M : ℝ) m s w → |P s w - base.price s w| ≤ (e : ℝ)
  residual : ∀ s w (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ),
    feasibleCeiling (M : ℝ) m s w → (∀ a, feasibleCeiling (M : ℝ) m a.2 (Z a)) →
    (∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) →
    let E := nominalExpectation (G := G) s σ
    let l := ∑ i, (w i - E (fun a ↦ Z a i))
    let B := E (fun a ↦ ∑ i, (Z a i - w i)^2)
    (P s w - E (fun a ↦ P a.2 (Z a))) -
      (base.price s w - E (fun a ↦ base.price a.2 (Z a))) ≤ (e : ℝ)*(l+B)

private theorem quad_piecewise (M : ℚ) :
    CertificatePayoffs.RationalPiecewiseOn (rationalPriceBox (I := I) M).realSet
      (quadPotential (M : ℝ)) := by
  let q : MvPolynomial I ℚ :=
    ∑ i, ((MvPolynomial.X i)^2 - MvPolynomial.C (M^2))
  convert CertificatePayoffs.RationalPiecewiseOn.of_polynomial (rationalPriceBox (I := I) M) q
    using 1
  funext w
  simp only [quadPotential, q, map_sum, map_sub, map_pow,
    CertificatePayoffs.evalAt_C, CertificatePayoffs.evalAt_X]

private theorem quad_smooth (M : ℝ) : ContDiff ℝ 2 (quadPotential (I := I) M) := by
  unfold quadPotential
  fun_prop

/-- Explicit rational correction of the approximate prices. The error bound
holds at every admissible root ceiling, so any strict margin can be retained
by making the approximation sufficiently accurate. -/
theorem correct_controlled_spline
    {M e : ℚ} {m : I → S → ℝ}
    {base : NominalLowerCertificate G (M : ℝ) m} {P : S → (I → ℝ) → ℝ}
    (approx : ControlledSplineApproximation base P e) (hM : 0 ≤ (M : ℝ))
    (he : 0 ≤ (e : ℝ)) (hscale : (e : ℝ)*(1+2*(M : ℝ)) ≤ 1)
    (B : ℝ) (bound : ∀ s w, feasibleCeiling (M : ℝ) m s w → P s w ≤ B) :
    ∃ cert : RationalSplineCertificate G M m,
      ∀ s w, feasibleCeiling (M : ℝ) m s w →
        base.price s w - cert.price s w ≤
          (e : ℝ)*(2+(1+2*(M : ℝ))*B+(Fintype.card I : ℝ)*(M : ℝ)^2) := by
  let a := (e : ℝ)*(1+2*(M : ℝ))
  let c : ℚ := 1-e*(1+2*M)
  have coeff : (c : ℝ) = 1-a := by simp [c, a, Rat.cast_sub, Rat.cast_mul, Rat.cast_add]
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  let price (s : S) (w : I → ℝ) := (1-a)*P s w + (e : ℝ)*quadPotential (M : ℝ) w - (e : ℝ)
  have leaf (s : S) (w : I → ℝ) (hw : feasibleCeiling (M : ℝ) m s w) (b : ℝ)
      (hb : 0 ≤ b) (hb' : base.price s w ≤ b) : price s w ≤ b := by
    have near := (abs_le.1 (approx.near s w hw)).2
    have hP : P s w ≤ b+(e : ℝ) := by linarith only [near, hb']
    have mul := mul_le_mul_of_nonneg_left hP (sub_nonneg.2 hscale)
    have quad := mul_nonpos_of_nonneg_of_nonpos he (quadPotential_nonpos (M : ℝ) m s w hw)
    have nonneg : 0 ≤ a*(b+(e : ℝ)) := mul_nonneg a0 (add_nonneg hb he)
    dsimp only [price]
    nlinarith only [mul, quad, nonneg]
  have leafGood (s : S) (C : Finset S) (hs : s ∈ C) (z : (I → ℝ) × (I → ℝ))
      (hz : z ∈ regionalMenu G 0 (M : ℝ) C m) (w : I → ℝ)
      (hw : feasibleCeiling (M : ℝ) m s w) (hc : ∀ i, z.2 i ≤ w i) :
      price s w ≤ ∑ i, (w i - z.1 i) := by
    apply leaf s w hw _ _ (base.good_le s C hs z hz w hw hc)
    exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr
      (((regionalMenu_subset_orderedBox _ _ _ _ hz i).2.1).trans (hc i))
  have step (s : S) (w : I → ℝ) (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ)
      (hw : feasibleCeiling (M : ℝ) m s w)
      (hZ : ∀ a, feasibleCeiling (M : ℝ) m a.2 (Z a))
      (cap : ∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) :
      price s w ≤ (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
        nominalTreeMean G s σ (fun a ↦ price a.2 (Z a)) :=
    corrected_nominal_step base P (e : ℝ) he hM hscale s w σ Z hw hZ cap
      (approx.residual s w σ Z hw hZ cap)
  have regular (s : S) : ContDiff ℝ 2 (price s) := by
    have h (k : ℝ) : ContDiff ℝ 2 (fun _ : I → ℝ ↦ k) := contDiff_const
    exact (((h (1-a)).mul (approx.smooth s)).add
      ((h (e : ℝ)).mul (quad_smooth (I := I) (M : ℝ)))).sub (h (e : ℝ))
  have pieces (s : S) : CertificatePayoffs.RationalPiecewiseOn
      (rationalPriceBox (I := I) M).realSet (price s) := by
    let box := rationalPriceBox (I := I) M
    rw [show price s = fun w ↦ (c : ℝ)*P s w + (e : ℝ)*quadPotential (M : ℝ) w - (e : ℝ) by
      funext w
      rw [coeff]]
    exact ((((CertificatePayoffs.RationalPiecewiseOn.const box c).mul (approx.pieces s)).add
      ((CertificatePayoffs.RationalPiecewiseOn.const box e).mul (quad_piecewise M))).sub
        (CertificatePayoffs.RationalPiecewiseOn.const box e))
  let cert : RationalSplineCertificate G M m :=
    { price := price
      timeout_le := fun s w hw ↦ leaf s w hw _
        (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hw i).2.1))
        (base.timeout_le s w hw)
      good_le := leafGood
      step := step
      smooth := regular
      polynomial := pieces }
  refine ⟨cert, fun s w hw ↦ ?_⟩
  change _ - price s w ≤ _
  have near := (abs_le.1 (approx.near s w hw)).1
  have hbound := mul_le_mul_of_nonneg_left (bound s w hw) a0
  have quad : -(Fintype.card I : ℝ)*(M : ℝ)^2 ≤ quadPotential (M : ℝ) w := by
    unfold quadPotential
    calc
      _ = ∑ _ : I, -((M : ℝ)^2) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by linarith only [sq_nonneg (w i)]
  have q := mul_le_mul_of_nonneg_left quad he
  dsimp only [price, a] at hbound ⊢
  nlinarith only [near, hbound, q]

end
end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.correct_controlled_spline
