module

public import CertificatePayoffs.FinalEquivalence

/-! # Rational spline certificates for uniform Nash equilibrium payoffs -/

@[expose] public section

open StochasticGame DeterministicGame DeterministicGame.RegionalOccupation

namespace UniformNashCertificates

variable {I S : Type} [Fintype I] [Fintype S]

/-- Failure of uniform Nash equilibrium payoff existence at an initial state
is equivalent to a rational spline certificate with a positive root margin. -/
theorem no_uniformAt_iff_rationalSpline (G : Game I S)
    (M : ℚ) (s : S) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAt G s ↔
      ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveFreeMargin cert s :=
  DeterministicGame.RegionalOccupation.no_uniformAt_iff_rationalSpline (G := G) M s hM

/-- Failure of a specified uniform Nash equilibrium payoff is equivalent
to a rational spline certificate with a positive distance-adjusted margin. -/
theorem no_uniformAtPayoff_iff_rationalSpline (G : Game I S)
    (M : ℚ) (s : S) (v : I → ℝ) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAtPayoff G s v ↔
      ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveTargetMargin cert s v :=
  DeterministicGame.RegionalOccupation.no_uniformAtPayoff_iff_rationalSpline (G := G) M s v hM

end UniformNashCertificates

#print axioms UniformNashCertificates.no_uniformAt_iff_rationalSpline
#print axioms UniformNashCertificates.no_uniformAtPayoff_iff_rationalSpline
