module

public import CertificatePayoffs.RationalCertificates

/-! # Rational spline certificates for uniform Nash equilibrium payoffs -/

@[expose] public section

open StochasticGame DeterministicGame DeterministicGame.RegionalOccupation

namespace UniformNashCertificates

variable {I S : Type} [Fintype I] [Fintype S]

set_option warn.sorry false in
/-- Failure of uniform Nash equilibrium payoff existence at an initial state
is equivalent to a rational spline certificate with a positive root margin. -/
theorem no_uniformAt_iff_rationalSpline (G : Game I S)
    (M : ℚ) (s : S) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAt G s ↔
      ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveFreeMargin cert s := by
  sorry

set_option warn.sorry false in
/-- Failure of a specified uniform Nash equilibrium payoff is equivalent
to a rational spline certificate with a positive distance-adjusted margin. -/
theorem no_uniformAtPayoff_iff_rationalSpline (G : Game I S)
    (M : ℚ) (s : S) (v : I → ℝ) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAtPayoff G s v ↔
      ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveTargetMargin cert s v := by
  sorry

end UniformNashCertificates
