module

public import CertificatePayoffs.NominalCertificates

/-! # Smooth certificate equivalence in the nominal multistate game -/

@[expose] public section

open StochasticGame Filter Set
open scoped ContDiff NNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

/-- The common limit of the independent-opponent finite-horizon and sampled
discounted upper minmax values. -/
def uniformUpperMinmax : I → S → ℝ :=
  Classical.choose (exists_uniform_floorPunishments G)

theorem uniformUpperMinmax_limits :
    (∀ i, Tendsto (discountSample G i) atTop (𝓝 (uniformUpperMinmax G i)) ∧
      Tendsto (finiteUpper G i) atTop (𝓝 (uniformUpperMinmax G i))) ∧
    UniformFloorPunishments G (uniformUpperMinmax G) :=
  Classical.choose_spec (exists_uniform_floorPunishments G)

variable {G}

/-- A common smoothing shift preserves the nominal price equality on each
class of compatible states. This is the local structure used by spline patching. -/
def HasNominalPatchAgreement (M : ℝ) (m : I → S → ℝ)
    (U : S → (I → ℝ) → ℝ) : Prop :=
  ∃ η > (0 : ℝ), ∀ s t w,
    (∀ a : I → ℝ, (∀ i, η ≤ a i ∧ a i ≤ 3*η) →
      w + a ∈ orthant m s ∧ w + a ∈ orthant m t ∧
        rightNominalPrice (G := G) M m s (w+a) =
          rightNominalPrice (G := G) M m t (w+a)) →
    U s w = U t w

private theorem smooth_of_positive_penalized_price
    (M : ℝ) (m : I → S → ℝ) (s : S) (penalty : (I → ℝ) → ℝ)
    (L : ℝ≥0) (lip : LipschitzWith L penalty) (gap : ℝ) (hg : 0 < gap)
    (root : ∀ w ∈ orthant m s, gap ≤ nominalTreePrice G M m s w + penalty w) :
    ∃ (cert : NominalLowerCertificate G M m) (d : ℝ), 0 < d ∧
      (∀ t, ContDiff ℝ 2 (cert.price t)) ∧
      HasNominalPatchAgreement (G := G) M m cert.price ∧
      ∀ w, feasibleCeiling M m s w → d ≤ cert.price s w + penalty w := by
  let A := (Fintype.card I : ℝ) + (L : ℝ) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let δ := gap / (6 * A)
  have hδ : 0 < δ := div_pos hg (by positivity)
  have δA : 6 * δ * A = gap := by
    dsimp only [δ]
    field_simp
  obtain ⟨U, smooth, hu, agree, timeout, good, step⟩ :=
    smooth_nominal_certificate_with_penalty M m s gap δ hδ penalty L lip root
  let cert : NominalLowerCertificate G M m :=
    ⟨U, fun t w hw ↦ timeout t w (fun i ↦ (hw i).2.1),
      fun t C hC z hz w hw ↦ good t C hC z hz w (fun i ↦ (hw i).2.1),
      fun t w σ Z hw hZ ↦ step t w σ Z (fun i ↦ (hw i).2.1)
        (fun a i ↦ (hZ a i).2.1)⟩
  refine ⟨cert, gap/2, by positivity, smooth, ⟨δ, hδ, agree⟩, fun w hw ↦ ?_⟩
  change gap / 2 ≤ U s w + penalty w
  have lower := hu w (fun i ↦ (hw i).2.1)
  dsimp only [A] at δA
  nlinarith only [lower, δA, hδ]

/-- Arbitrary nominal multistate games have a smooth lower certificate with
positive root margin exactly when uniform payoff existence fails there. -/
theorem no_uniformAt_iff_smooth_nominal_certificate [Nonempty I]
    (M : ℝ) (s : S) (hM : G.rewardBound < M) :
    (¬ UniformAt G s) ↔
      ∃ (cert : NominalLowerCertificate G M (uniformUpperMinmax G)) (gap : ℝ),
        0 < gap ∧ (∀ t, ContDiff ℝ 2 (cert.price t)) ∧
        HasNominalPatchAgreement (G := G) M (uniformUpperMinmax G) cert.price ∧
        ∀ w, feasibleCeiling M (uniformUpperMinmax G) s w → gap ≤ cert.price s w := by
  let m := uniformUpperMinmax G
  have lim : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i)) :=
    fun i ↦ ((uniformUpperMinmax_limits G).1 i).1
  constructor
  · intro failure
    have region := uniform_regionalControllers_of_sample_limits M m hM.le lim
    obtain ⟨gap, hg, positive⟩ := positive_nominal_price_of_sample_limits G M m s
      hM.le lim region failure
    simpa only [add_zero] using smooth_of_positive_penalized_price M m s
      (fun _ : I → ℝ ↦ 0) 0 (LipschitzWith.const (α := I → ℝ) (0 : ℝ)) gap hg
      (fun w hw ↦ by simpa only [add_zero] using positive w hw)
  · rintro ⟨cert, gap, hg, _, _, positive⟩
    exact no_uniformAt_of_positive_nominal_certificate s hM lim cert gap hg positive

/-- The specified-payoff variant has the same local tests and adds the
sup-norm distance from the specified payoff to the root test. -/
theorem no_uniformAtPayoff_iff_smooth_nominal_certificate [Nonempty I]
    (M : ℝ) (s : S) (v : I → ℝ) (hM : G.rewardBound < M) :
    (¬ UniformAtPayoff G s v) ↔
      ∃ (cert : NominalLowerCertificate G M (uniformUpperMinmax G)) (gap : ℝ),
        0 < gap ∧ (∀ t, ContDiff ℝ 2 (cert.price t)) ∧
        HasNominalPatchAgreement (G := G) M (uniformUpperMinmax G) cert.price ∧
        ∀ w, feasibleCeiling M (uniformUpperMinmax G) s w →
          gap ≤ cert.price s w + dist w v := by
  let m := uniformUpperMinmax G
  have lim : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i)) :=
    fun i ↦ ((uniformUpperMinmax_limits G).1 i).1
  constructor
  · intro failure
    have region := uniform_regionalControllers_of_sample_limits M m hM.le lim
    have floor := (uniformUpperMinmax_limits G).2
    have bound (i : I) (t : S) : |m i t| ≤ M := by
      apply le_of_tendsto (tendsto_pi_nhds.1 (lim i) t).abs
      apply Eventually.of_forall
      intro n
      exact (discountedBellman_bound G i _ _ _ t).trans hM.le
    obtain ⟨gap, hg, positive⟩ := positive_nominal_price_of_payoff_failure M m s v
      hM.le bound floor region failure
    exact smooth_of_positive_penalized_price M m s (dist · v) 1 (LipschitzWith.dist_left v) gap hg
      positive
  · rintro ⟨cert, gap, hg, _, _, positive⟩
    exact no_uniformAtPayoff_of_positive_nominal_certificate s v hM lim cert gap hg positive

end
end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.no_uniformAt_iff_smooth_nominal_certificate
#print axioms DeterministicGame.RegionalOccupation.no_uniformAtPayoff_iff_smooth_nominal_certificate
