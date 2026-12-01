module

public import CertificatePayoffs.RationalPiecewise
public import CertificatePayoffs.SmoothEquivalence

/-! # Rational piecewise-polynomial certificates and their soundness -/

@[expose] public section

open StochasticGame

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

/-- The closed rational price box, common to all states. -/
def rationalPriceBox (M : ℚ) : CertificatePayoffs.RationalBox I :=
  ⟨fun _ ↦ -M, fun _ ↦ M⟩

omit [Fintype I] [Fintype S] in
theorem feasibleCeiling_mem_rationalPriceBox {M : ℚ} {m : I → S → ℝ} {s : S} {w : I → ℝ}
    (h : feasibleCeiling (M : ℝ) m s w) :
    w ∈ (rationalPriceBox (I := I) M).realSet := by
  intro i
  simpa only [rationalPriceBox, Rat.cast_neg] using And.intro (h i).1 (h i).2.2

/-- A lower Bellman certificate represented by finite rational polynomial pieces
on a compact payoff box. Each state's price has two continuous derivatives. -/
structure RationalSplineCertificate (G : Game I S) (M : ℚ) (m : I → S → ℝ)
    extends NominalLowerCertificate G (M : ℝ) m where
  smooth : ∀ s, ContDiff ℝ 2 (price s)
  polynomial : ∀ s, CertificatePayoffs.RationalPiecewiseOn
    (rationalPriceBox (I := I) M).realSet (price s)

/-- A root margin with an explicitly given target payoff. -/
def PositiveTargetMargin {M : ℚ} {m : I → S → ℝ}
    (cert : RationalSplineCertificate G M m) (s : S) (v : I → ℝ) : Prop :=
  ∃ gap > (0 : ℝ), ∀ w, feasibleCeiling (M : ℝ) m s w → gap ≤ cert.price s w + dist w v

/-- A root margin independent of the choice of target payoff. -/
def PositiveFreeMargin {M : ℚ} {m : I → S → ℝ}
    (cert : RationalSplineCertificate G M m) (s : S) : Prop :=
  ∃ gap > (0 : ℝ), ∀ w, feasibleCeiling (M : ℝ) m s w → gap ≤ cert.price s w

/-- Soundness for a specified payoff. -/
theorem not_uniformAtPayoff_of_rationalSpline {M : ℚ} {s : S} {v : I → ℝ}
    (hM : G.rewardBound < (M : ℝ))
    (cert : RationalSplineCertificate G M (uniformUpperMinmax G))
    (hm : PositiveTargetMargin cert s v) :
    ¬ UniformAtPayoff G s v := by
  obtain ⟨gap, pos, margin⟩ := hm
  exact no_uniformAtPayoff_of_positive_nominal_certificate s v hM
    (fun i ↦ ((uniformUpperMinmax_limits G).1 i).1) cert.toNominalLowerCertificate gap pos margin

/-- Soundness independently of the payoff to be attained. -/
theorem not_uniformAt_of_rationalSpline {M : ℚ} {s : S}
    (hM : G.rewardBound < (M : ℝ))
    (cert : RationalSplineCertificate G M (uniformUpperMinmax G))
    (hm : PositiveFreeMargin cert s) :
    ¬ UniformAt G s := by
  obtain ⟨gap, pos, margin⟩ := hm
  exact no_uniformAt_of_positive_nominal_certificate s hM
    (fun i ↦ ((uniformUpperMinmax_limits G).1 i).1) cert.toNominalLowerCertificate gap pos margin

end
end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.not_uniformAtPayoff_of_rationalSpline
#print axioms DeterministicGame.RegionalOccupation.not_uniformAt_of_rationalSpline
