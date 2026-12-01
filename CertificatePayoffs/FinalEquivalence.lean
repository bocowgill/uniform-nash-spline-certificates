module

public import CertificatePayoffs.AllInitialStates
public import CertificatePayoffs.SplineFineGrid
public import CertificatePayoffs.SplineDensityTransport

/-! # Rational piecewise-polynomial certificates for uniform Nash payoffs -/

@[expose] public section

open StochasticGame CertificatePayoffs CertificatePayoffs.GridWeights

namespace DeterministicGame.RegionalOccupation

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

theorem controlledSplineDensity (M : ℚ) (m : I → S → ℝ) :
    ControlledSplineDensity G M m := by
  refine controlledSplineDensity_of_local_density (G := G) exists_rationalSpline_near_C2 ?_
  intro B h hh
  obtain ⟨C,hC,bound⟩ := tensorWeight_sqrt_gradient_bound (I := I) h hh
  exact ⟨C,hC,fun k x _ ↦ bound B k x⟩

/-- Failure at the specified payoff exactly characterizes the existence of a
rational piecewise-polynomial Bellman certificate with positive target margin. -/
theorem no_uniformAtPayoff_iff_rationalSpline
    (M : ℚ) (s : S) (v : I → ℝ) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAtPayoff G s v ↔
      ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveTargetMargin cert s v := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    let := h
    constructor
    · intro hn
      exact (hn (uniformAtPayoff_of_isEmpty G s v)).elim
    · rintro ⟨cert, margin⟩
      exact not_uniformAtPayoff_of_rationalSpline hM cert margin
  | inr h =>
    let := h
    exact no_uniformAtPayoff_iff_rationalSpline_of_density M s v hM
      (controlledSplineDensity M _)

/-- Failure of existence of any uniform equilibrium payoff exactly
characterizes the existence of a rational certificate with positive free margin. -/
theorem no_uniformAt_iff_rationalSpline
    (M : ℚ) (s : S) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAt G s ↔
      ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveFreeMargin cert s := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    let := h
    constructor
    · intro hn
      exact (hn ((uniformAt_iff_exists_payoff G s).2
        ⟨0,uniformAtPayoff_of_isEmpty G s 0⟩)).elim
    · rintro ⟨cert, margin⟩
      exact not_uniformAt_of_rationalSpline hM cert margin
  | inr h =>
    let := h
    exact no_uniformAt_iff_rationalSpline_of_density M s hM (controlledSplineDensity M _)

/-- When a single profile and threshold must serve every initial state,
failure is witnessed by a certificate at some initial state. -/
theorem no_uniformAtAll_iff_exists_rationalSpline
    (M : ℚ) (hM : G.rewardBound < (M : ℝ)) :
    ¬ G.HasUniformPayoffs (fun _ _ ↦ True) ↔
      ∃ s, ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveFreeMargin cert s := by
  simp only [← uniformAtAll_iff G, not_forall, no_uniformAt_iff_rationalSpline M _ hM]

/-- The analogous all-initial-states equivalence for a prescribed payoff
at each publicly observed initial state. -/
theorem no_uniformAtAllPayoffs_iff_exists_rationalSpline
    (M : ℚ) (v : S → I → ℝ) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAtAllPayoffs G v ↔
      ∃ s, ∃ cert : RationalSplineCertificate G M (uniformUpperMinmax G),
        PositiveTargetMargin cert s (v s) := by
  simp only [← uniformAtAllPayoffs_iff G v, not_forall,
    no_uniformAtPayoff_iff_rationalSpline M _ _ hM]

end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.controlledSplineDensity
#print axioms DeterministicGame.RegionalOccupation.no_uniformAtPayoff_iff_rationalSpline
#print axioms DeterministicGame.RegionalOccupation.no_uniformAt_iff_rationalSpline

#print axioms DeterministicGame.RegionalOccupation.no_uniformAtAll_iff_exists_rationalSpline
#print axioms DeterministicGame.RegionalOccupation.no_uniformAtAllPayoffs_iff_exists_rationalSpline
